#!/usr/bin/env bash
# patch/equiv/ccomp.sh [MODE...]: the exhaustive driver with V and H compiled by CompCert's ccomp, the compiler of the theorems' semantics
# (U and P stay gcc's: ccomp does not take OpenSSL's real headers).  ccomp must be on PATH.
set -eu
. "$(dirname "$0")/env.sh"
D=$W/t/cc; mkdir -p "$D"; cd "$D"; B=$W/build-rel
F="-O -w -DNDEBUG -I$REPO/patch/include -I$REPO/include"
ccomp $F -c "$PUNY" -o pun.o; ccomp $F -c "$REPO/patch/units/packet_ext.c" -o ext.o; ccomp -O -w -c "$REPO/quickproof/libc/libc.c" -o libc.o
EXPORTS="ossl_a2ulabel ossl_punycode_decode CRYPTO_set_mem_functions CRYPTO_malloc CRYPTO_zalloc CRYPTO_free BUF_MEM_grow WPACKET_memcpy"
for v in V H; do
  ccomp $F -c "$REPO/patch/shim/ossl_shim.c" -o $v.shim.o
  ld -r pun.o ext.o $v.shim.o libc.o -o $v.rel.o
  args=""; for s in $EXPORTS; do args="$args --redefine-sym $s=${v}_$s --keep-global-symbol=${v}_$s"; done
  objcopy $args --redefine-sym malloc=V_malloc --redefine-sym free=V_free $v.rel.o $v.o
done
gcc -std=gnu17 -O3 -g0 -w $LANEFL -I$B/include "$E/exh.c" "$W/t/o3/U.o" "$W/t/o3/P.o" V.o H.o $B/libcrypto.a -lpthread -ldl -o exh_cc
for m in ${*:-fail a2upre}; do ./exh_cc $m 0 1; done
