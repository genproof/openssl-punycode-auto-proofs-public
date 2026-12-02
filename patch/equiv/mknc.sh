#!/usr/bin/env bash
# mknc.sh OUT CC BUILD "FLAGS": crypto/x509/v3_ncons.c twice through wrapper sources that #define every defined global to a
# prefixed name: U_ calls upstream's ossl_a2ulabel, V_ the patched build's.  Wrappers, not objcopy: ASan's module hash and ODR
# indicators must differ between the two copies.
set -eu
. "$(dirname "$0")/env.sh"
OUT=$1; CC=$2; BUILD=$3; FL=$4
REAL=$(real_flags "$BUILD")
mkdir -p "$OUT"
gcc -std=gnu17 -O0 -g0 -w $REAL -c "$W/ossl-repo/crypto/x509/v3_ncons.c" -o "$OUT/nc_plain.o"
for v in U V; do
  f=$OUT/nc_$v.c
  { echo "/* wrapper $v */"
    for s in $(nm --defined-only --extern-only "$OUT/nc_plain.o" | awk '{print $3}'); do echo "#define $s ${v}_$s"; done
    echo "#define ossl_a2ulabel ${v}_ossl_a2ulabel"
    echo "#include \"$W/ossl-repo/crypto/x509/v3_ncons.c\""; } > "$f"
  $CC $FL -w $REAL -c "$f" -o "$OUT/nc_$v.o"
done
