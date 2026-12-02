#!/usr/bin/env bash
# mkobjs.sh OUTDIR CC BUILD "CFLAGS": U, P against the real headers of BUILD (they call its libcrypto), and V, H: the units
# clightgen takes, each set in one relocatable object that exports the entry points the tests need; malloc and free redirected.
# Overrides for mutants and coverage: USRC PSRC VPSRC EXTSRC SHIMSRC VSHIMSRC HSHIMSRC HDR (a directory searched before patch/include),
# and extra flags PFL VFL HFL.
set -eu
. "$(dirname "$0")/env.sh"
OUT=$1; CC=$2; BUILD=$3; FL=$4
USRC=${USRC:-$W/var/punycode_U.c}; PSRC=${PSRC:-$PUNY}; VPSRC=${VPSRC:-$PSRC}
EXTSRC=${EXTSRC:-$REPO/patch/units/packet_ext.c}; SHIMSRC=${SHIMSRC:-$REPO/patch/shim/ossl_shim.c}
LIBC=$REPO/quickproof/libc/libc.c
REAL=$(real_flags "$BUILD")
SHIM="-DNDEBUG ${HDR:+-I$HDR} -I$REPO/patch/include -I$REPO/include"
mkdir -p "$OUT"
ren() { objcopy --redefine-sym ossl_a2ulabel=$2_ossl_a2ulabel --redefine-sym ossl_punycode_decode=$2_ossl_punycode_decode "$1"; }
$CC $FL -w $REAL -c "$USRC" -o "$OUT/U.o"; ren "$OUT/U.o" U
$CC $FL ${PFL:-} -w $REAL -c "$PSRC" -o "$OUT/P.o"; ren "$OUT/P.o" P
# the framework's libc must not compile to calls to itself
NB="-fno-builtin"
case "$CC" in *gcc*) NB="$NB -fno-tree-loop-distribute-patterns";; esac
$CC $FL $NB -w $SHIM -c "$EXTSRC" -o "$OUT/ext.o"
$CC $FL $NB -w -c "$LIBC" -o "$OUT/libc.o"
EXPORTS="ossl_a2ulabel ossl_punycode_decode CRYPTO_set_mem_functions CRYPTO_malloc CRYPTO_zalloc CRYPTO_free BUF_MEM_grow WPACKET_memcpy"
for v in V H; do
  vf=${VFL:-}; [ $v = H ] && vf=${HFL:-}
  $CC $FL $vf $NB -w $SHIM -c "$VPSRC" -o "$OUT/$v.pun.o"
  # one shim object per build, every global under a name of its own: ASan keeps statics in COMDATs keyed by a hash of the module's
  # external names, and globals in COMDATs keyed by their own name.  With one name the linker keeps one copy for V and H, so V would
  # run on H's custom allocators, and data mutants on one side would not show.
  ss=${VSHIMSRC:-$SHIMSRC}; [ $v = H ] && ss=${HSHIMSRC:-$SHIMSRC}
  $CC $FL $NB -w $SHIM -Dossl_shim_fail_next=ossl_shim_fail_next_$v -Dossl_shim_zalloc_failed=ossl_shim_zalloc_failed_$v \
      -Dossl_shim_live=ossl_shim_live_$v -c "$ss" -o "$OUT/$v.shim.o"
  ld -r "$OUT/$v.pun.o" "$OUT/ext.o" "$OUT/$v.shim.o" "$OUT/libc.o" -o "$OUT/$v.rel.o"
  args=""; for s in $EXPORTS; do
    n=$(nm "$OUT/$v.rel.o" | awk -v s="$s" '$2=="T" && ($3==s || $3=="'$v'_"s) {print $3}' | head -1)
    [ -n "$n" ] || continue
    [ "$n" = "$s" ] && args="$args --redefine-sym $s=${v}_$s"
    args="$args --keep-global-symbol=${v}_$s"; done
  objcopy $args --redefine-sym malloc=V_malloc --redefine-sym free=V_free "$OUT/$v.rel.o" "$OUT/$v.o"
done
