#!/usr/bin/env bash
# patch/equiv/run_mutants_o3.sh [SECONDS]: the other harnesses must see differences too, without sanitizers: a mutant of each hunk
# through the -O3 fuzz target, and through the gcc -O3 exhaustive driver.  A run that dies on its comparator counts.
. "$(dirname "$0")/env.sh"
cd "$W"; BUD=${1:-60}; M=$W/fz/mut; B=$W/build-rel
for n in m01_nul_after_fail m02_no_break m03_copy_short m04_copy_forward m05_d1_toggled m06_d1_only_XN m07_d1_wider_3chars \
         m08_byte_past_end m13_olen_on_failure m21_strlen_signed m23_prefix_compare m30_endfirst_set m31_maxsize_off; do
  d=$M/$n; env=""
  [ -f $d/punycode.c ] && env="PSRC=$d/punycode.c"
  [ -f $d/packet_ext.c ] && env="EXTSRC=$d/packet_ext.c"
  [ -f $d/ossl_shim.c ] && env="SHIMSRC=$d/ossl_shim.c"
  [ -d $d/inc ] && env="HDR=$d/inc"
  [ -f $d/U_only.c ] && env="USRC=$d/U_only.c"
  [ -f $d/P_only.c ] && env="PSRC=$d/P_only.c VPSRC=$PUNY"
  [ -f $d/V_only.c ] && env="VPSRC=$d/V_only.c"
  [ -f $d/V_shim.c ] && env="VSHIMSRC=$d/V_shim.c"
  [ -f $d/H_shim.c ] && env="HSHIMSRC=$d/H_shim.c"
  # -O3 fuzz target
  env $env "$E/mkobjs.sh" $d/o3 "$CLANG" "$B" "-O3 -g0 -fsanitize=fuzzer-no-link" > $d/o3.log 2>&1
  $CLANG -O3 -g0 $LANEFL -fsanitize=fuzzer,fuzzer-no-link -w -I$B/include "$E/fz_script.c" $d/o3/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o $d/fzo3 2>>$d/o3.log
  rm -rf $d/co3; mkdir -p $d/co3
  (cd $d; timeout $((BUD+30)) ./fzo3 -dict="$E/fz.dict" -max_len=8192 -max_total_time=$BUD -artifact_prefix=$d/o3crash- co3 "$W/fz/seed" > fzo3.log 2>&1)
  if ls $d | grep -q '^o3crash-'; then a="KILLED: $(grep -m1 '^DIFF' $d/fzo3.log | cut -c1-40)"; else a="SURVIVED"; fi
  # gcc -O3 exhaustive driver: the mode that reaches the hunk, first to fail stops
  env $env "$E/mkobjs.sh" $d/g3 gcc "$B" "-std=gnu17 -O3 -g0 -pthread" >> $d/o3.log 2>&1
  gcc -std=gnu17 -O3 -g0 -w $LANEFL -I$B/include "$E/exh.c" $d/g3/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o $d/exh 2>>$d/o3.log
  x=SURVIVED; for m in a2udot decalpha a2upre fail; do
    timeout $BUD $d/exh $m 0 1 > $d/exh.$m.log 2>&1; rc=$?
    if grep -q '^DIFF' $d/exh.$m.log; then x="KILLED by $m: $(grep -m1 '^DIFF' $d/exh.$m.log | cut -c1-34)"; break; fi
  done
  # the two mutants these modes cannot reach within the budget: the slice of a2u4 that starts with x, and adv.c's names of 3 labels
  if [ "$x" = SURVIVED ]; then
    timeout $BUD $d/exh a2u4 120 256 > $d/exh.a2u4.log 2>&1
    if grep -q '^DIFF' $d/exh.a2u4.log; then x="KILLED by a2u4: $(grep -m1 '^DIFF' $d/exh.a2u4.log | cut -c1-34)"; fi
  fi
  if [ "$x" = SURVIVED ]; then
    gcc -std=gnu17 -O3 -g0 -w $LANEFL -DOPENSSL_BUILDING_OPENSSL -I$B/include -I$B "$E/adv.c" $d/g3/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o $d/adv 2>>$d/o3.log
    timeout $BUD $d/adv labels3 > $d/adv.log 2>&1
    if grep -q '^DIFF' $d/adv.log; then x="KILLED by adv labels3: $(grep -m1 '^DIFF' $d/adv.log | cut -c1-34)"; fi
  fi
  printf '%-30s fz_o3 %-48s exh %s\n' "$n" "$a" "$x"
done
