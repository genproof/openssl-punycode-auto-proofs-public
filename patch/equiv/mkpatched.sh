#!/usr/bin/env bash
# patch/equiv/mkpatched.sh: the patched library.  Upstream's libcrypto with crypto/punycode.c's object replaced by the units clightgen
# takes, linked into one object that exports only upstream's two symbols, so the unit's WPACKET functions, allocator and C library
# stay private to ossl_a2ulabel: crypto/packet.c, crypto/mem.c and everything else are upstream's objects, and ssl/ and the DER
# encoders keep calling them.  Then upstream's whole test suite, with the punycode and x509 fuzz corpora when $W/corpora has them.
set -eu
. "$(dirname "$0")/env.sh"
cd "$W"; rsync -a --delete build-rel/ build-pat/
D=$W/t/lib; mkdir -p "$D"
FL="-O3 -g0 -fPIC -pthread -m64 -std=gnu17 -w -DNDEBUG -I$REPO/patch/include -I$REPO/include"
NB="-fno-builtin -fno-tree-loop-distribute-patterns"
gcc $FL -c "$PUNY" -o "$D/pun.o"
gcc $FL -c "$REPO/patch/units/packet_ext.c" -o "$D/ext.o"
gcc $FL $NB -c "$REPO/patch/shim/ossl_shim.c" -o "$D/shim.o"
gcc -O3 -g0 -fPIC -std=gnu17 -w $NB -c "$REPO/quickproof/libc/libc.c" -o "$D/libc.o"
ld -r "$D/pun.o" "$D/ext.o" "$D/shim.o" "$D/libc.o" -o "$D/rel.o"
objcopy --keep-global-symbol=ossl_a2ulabel --keep-global-symbol=ossl_punycode_decode "$D/rel.o" "$D/patched.o"
cp "$D/patched.o" build-pat/crypto/libcrypto-lib-punycode.o
if [ -d corpora ]; then mkdir -p build-pat/fuzz/corpora; cp -a corpora/punycode corpora/x509 build-pat/fuzz/corpora/; fi
cd build-pat; make -j$JOBS > make3.log 2>&1
[ "${1:-}" = notest ] && exit 0
HARNESS_JOBS=$JOBS make test > test.log 2>&1
