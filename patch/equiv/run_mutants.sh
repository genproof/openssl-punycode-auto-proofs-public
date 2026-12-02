#!/usr/bin/env bash
# patch/equiv/run_mutants.sh [SECONDS] [MUTANT...]: the mutants of mkmutants.py (default: all) through the script fuzzer, the mutants of the prefix test also
# through the name-constraint fuzzer, the allocator's and BUF_MEM_grow's through adv.c, and the positive control -DSTRICT_ERR on the
# unmodified code.  The verdict of a mutant comes from its artifact.  Equivalent mutants do not belong in the list.
. "$(dirname "$0")/env.sh"
cd "$W"; M=$W/fz/mut; mkdir -p "$M"
AO="ASAN_OPTIONS=detect_leaks=1:allocator_may_return_null=1"
BUD=${1:-180}; shift || true
names=$(python3 "$E/mkmutants.py" "$M")
[ $# -gt 0 ] && names="$*"
B=$W/build-asan
for n in $names; do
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
  env $env "$E/mkobjs.sh" $d/o "$CLANG" "$B" "$SANFL" > $d/build.log 2>&1 || { echo "$n: BUILD FAILED"; continue; }
  $CLANG $SANFL $LANEFL -fsanitize=fuzzer -w -I$B/include "$E/fz_script.c" $d/o/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o $d/fz 2>>$d/build.log || { echo "$n: LINK FAILED"; continue; }
  mkdir -p $d/corpus
  (cd $d; env $AO timeout $((BUD+60)) ./fz -detect_leaks=0 -dict="$E/fz.dict" -max_len=8192 -max_total_time=$BUD -artifact_prefix=$d/ corpus "$W/fz/seed" > fuzz.log 2>&1)
  case $n in *_d1_*)
    "$E/mknc.sh" $d/o "$CLANG" "$B" "$SANFL" >> $d/build.log 2>&1
    $CLANG $SANFL $LANEFL -fsanitize=fuzzer -w -DOPENSSL_BUILDING_OPENSSL -I$B/include -I$B "$E/fz_nc.c" $d/o/nc_U.o $d/o/nc_V.o $d/o/U.o $d/o/V.o $B/libcrypto.a -lpthread -ldl -o $d/fznc 2>>$d/build.log
    mkdir -p $d/nccorpus
    (cd $d; env $AO timeout $((BUD+60)) ./fznc -detect_leaks=0 -dict="$E/fz_nc.dict" -max_len=2048 -max_total_time=$BUD -artifact_prefix=$d/ncrash- nccorpus "$W/fz/nc_seed" > ncfuzz.log 2>&1);;
  m4*|m26*|m27*)
    env $env "$E/mkobjs.sh" $d/g3 gcc "$W/build-rel" "-std=gnu17 -O3 -g0 -pthread" >> $d/build.log 2>&1
    gcc -std=gnu17 -O3 -g0 -w $LANEFL -DOPENSSL_BUILDING_OPENSSL -I$W/build-rel/include -I$W/build-rel "$E/adv.c" $d/g3/{U,P,V,H}.o $W/build-rel/libcrypto.a -lpthread -ldl -o $d/adv 2>>$d/build.log
    for m in mem bufmem; do $d/adv $m > $d/adv.$m.log 2>&1 || true; done;;
  esac
done
d=$M/control_strict_err; mkdir -p $d/corpus
$CLANG $SANFL $LANEFL -fsanitize=fuzzer -DSTRICT_ERR -w -I$B/include "$E/fz_script.c" fz/o_san/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o $d/fz
(cd $d; env $AO timeout 90 ./fz -detect_leaks=0 -dict="$E/fz.dict" -max_len=8192 -max_total_time=30 -artifact_prefix=$d/ corpus "$W/fz/seed" > fuzz.log 2>&1)
killed=0; total=0
for n in $names control_strict_err; do d=$M/$n; total=$((total+1))
  art=$(ls $d | grep -E "^(crash|leak|timeout|oom)-" | head -1)
  why=$(grep -m1 -E "^DIFF|ERROR: AddressSanitizer|runtime error|ERROR: LeakSanitizer|on a custom allocator|not on the custom allocator|deadly signal" $d/fuzz.log | cut -c1-60)
  adv=$(cat $d/adv.*.log 2>/dev/null | grep -m1 '^DIFF' | cut -c1-60)
  # a sanitizer report in the log counts too: core_init's check can die before libFuzzer has an input to save
  if [ -n "$art" ] || [ -n "$why" ]; then killed=$((killed+1)); printf '%-30s KILLED   %s\n' "$n" "$why"
  elif [ -n "$adv" ]; then killed=$((killed+1)); printf '%-30s KILLED   by adv.c: %s\n' "$n" "$adv"
  else printf '%-30s SURVIVED\n' "$n"; fi
  if [ -f $d/ncfuzz.log ]; then
    if ls $d | grep -q '^ncrash-'; then printf '%-30s KILLED   by the name-constraint fuzzer too\n' ""; else printf '%-30s survived the name-constraint fuzzer\n' ""; fi; fi
done
echo "$killed of $total killed"
