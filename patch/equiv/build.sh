#!/usr/bin/env bash
# patch/equiv/build.sh: every test binary, on the repository's current code.
set -eu
. "$(dirname "$0")/env.sh"
cd "$W"; mkdir -p var; python3 "$E/mkvariants.py" ossl-repo/crypto/punycode.c var
mkdir -p fz t
B=$W/build-asan
"$E/mkobjs.sh" fz/o_san "$CLANG" "$B" "$SANFL"; "$E/mknc.sh" fz/o_san "$CLANG" "$B" "$SANFL"
$CLANG $SANFL $LANEFL -fsanitize=fuzzer -w -I$B/include "$E/fz_script.c" fz/o_san/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o fz/fz_san
$CLANG $SANFL $LANEFL -fsanitize=fuzzer -DPRINT_STATS -w -DOPENSSL_BUILDING_OPENSSL -I$B/include -I$B "$E/fz_nc.c" fz/o_san/nc_U.o fz/o_san/nc_V.o fz/o_san/U.o fz/o_san/V.o $B/libcrypto.a -lpthread -ldl -o fz/fz_nc_san
B=$W/build-rel
"$E/mkobjs.sh" fz/o_o3 "$CLANG" "$B" "-O3 -g0 -fsanitize=fuzzer-no-link"
$CLANG -O3 -g0 $LANEFL -fsanitize=fuzzer,fuzzer-no-link -w -I$B/include "$E/fz_script.c" fz/o_o3/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o fz/fz_o3
"$E/mkobjs.sh" t/o3 gcc "$B" "-std=gnu17 -O3 -g0 -pthread"
for p in exh adv; do gcc -std=gnu17 -O3 -g0 -w $LANEFL -DOPENSSL_BUILDING_OPENSSL -I$B/include -I$B "$E/$p.c" t/o3/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o t/$p; done
gcc -std=gnu17 -O3 -g0 -w $LANEFL -I$B/include "$E/replay.c" "$E/fz_script.c" t/o3/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o t/replay_gcc_o3
# the unit's string functions against glibc's and crypto/o_str.c + crypto/ctype.c, signed and unsigned char
mkdir -p t/sc; REAL=$(real_flags "$B")
for sg in signed unsigned; do F=""; [ $sg = unsigned ] && F=-funsigned-char
  gcc -std=gnu17 -O2 $F -w $REAL -c ossl-repo/crypto/o_str.c -o t/sc/ostr.$sg.o; gcc -std=gnu17 -O2 $F -w $REAL -c ossl-repo/crypto/ctype.c -o t/sc/ctype.$sg.o
  objcopy --redefine-sym OPENSSL_strncasecmp=r_strncasecmp t/sc/ostr.$sg.o
  ld -r t/sc/ostr.$sg.o t/sc/ctype.$sg.o -o t/sc/real.$sg.o
  args=""; for s in $(nm --defined-only --extern-only t/sc/real.$sg.o | awk '{print $3}'); do [ "$s" = r_strncasecmp ] || args="$args --localize-symbol=$s"; done
  objcopy $args t/sc/real.$sg.o
  gcc -std=gnu17 -O2 -fno-builtin $F -w -DNDEBUG -I"$REPO/patch/include" -I"$REPO/include" "$E/shimcmp.c" t/sc/real.$sg.o $B/libcrypto.a -lpthread -ldl -o t/sc/shimcmp.$sg
done
[ -f t/l512.txt ] || python3 "$E/mkvectors.py" t
[ -d fz/seed ] || python3 "$E/mkseeds.py" fz/seed
