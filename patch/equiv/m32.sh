#!/usr/bin/env bash
# patch/equiv/m32.sh: i386.  No 32-bit libc is needed: t32.c is freestanding, and O and V bring the shim and the framework's libc.
# It compares O (upstream on the shim) with V (the patched build) on small strings.
set -eu
. "$(dirname "$0")/env.sh"
D=$W/t/m32; mkdir -p $D/stub/gnu; : > $D/stub/gnu/stubs-32.h; cd $D
INC="-Istub -isystem /usr/include/x86_64-linux-gnu"
FS="-m32 -O2 -g0 -ffreestanding -fno-builtin -fno-stack-protector -fno-pic -w"
F="$FS -DNDEBUG $INC -I$REPO/patch/include -I$REPO/include"
$CLANG $F -c "$REPO/patch/units/packet_ext.c" -o ext.o; $CLANG $F -c "$REPO/patch/shim/ossl_shim.c" -o shim.o; $CLANG $FS $INC -c "$REPO/quickproof/libc/libc.c" -o libc.o
for v in V O; do src=$PUNY; [ $v = O ] && src=$W/var/punycode_U.c
  $CLANG $F -c "$src" -o $v.pun.o; ld -m elf_i386 -r $v.pun.o ext.o shim.o libc.o -o $v.rel.o
  objcopy --redefine-sym ossl_a2ulabel=${v}_ossl_a2ulabel --redefine-sym ossl_punycode_decode=${v}_ossl_punycode_decode --redefine-sym malloc=V_malloc --redefine-sym free=V_free --keep-global-symbol=${v}_ossl_a2ulabel --keep-global-symbol=${v}_ossl_punycode_decode $v.rel.o $v.o
done
$CLANG $FS $LANEFL -c "$E/t32.c" -o t32.o; ld -m elf_i386 -static t32.o V.o O.o -o t32; ./t32
