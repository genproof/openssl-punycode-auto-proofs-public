#!/usr/bin/env bash
# patch/equiv/cmp_all.sh: per-function machine code at -O3, gcc and clang, normalised addresses, -g0:
#   punycode.c on the real headers (NDEBUG, debug, -funsigned-char): C1 against C2, and C2 against C3.  C1 against the source clightgen
#     takes (the header shim), which has the private string functions too;
#   packet.c against packet_ext.c: on the real headers, on the shim with the bit-field of upstream's header, on the shim as it is.
. "$(dirname "$0")/env.sh"
cd "$W"; B=$W/build-rel; O=var/obj; mkdir -p $O
REAL=$(real_flags "$B"); DBG=${REAL/-DNDEBUG /}; SHIM="-DNDEBUG -I$REPO/patch/include -I$REPO/include"
F="WPACKET_allocate_bytes WPACKET_reserve_bytes WPACKET_init_static_len WPACKET_put_bytes__ WPACKET_memcpy WPACKET_get_curr WPACKET_cleanup"
for cc in gcc clang; do c=gcc; [ $cc = clang ] && c=$CLANG; s=""; [ $cc = gcc ] && s=-std=gnu17
  for v in U C2 C3; do
    $c $s -O3 -g0 -fPIC -w $REAL -c var/punycode_$v.c -o $O/$v.$cc.real.o
    $c $s -O3 -g0 -fPIC -w $DBG -c var/punycode_$v.c -o $O/$v.$cc.debug.o
    $c $s -O3 -g0 -fPIC -funsigned-char -w $REAL -c var/punycode_$v.c -o $O/$v.$cc.uchar.o
  done
  $c $s -O3 -g0 -fPIC -w $SHIM -c var/punycode_C3.c -o $O/V.$cc.o
  for cfg in real debug uchar; do
    echo "== $cc -O3 $cfg: C1 vs C2"; python3 "$E/cmpasm.py" $O/U.$cc.$cfg.o $O/C2.$cc.$cfg.o
    echo "== $cc -O3 $cfg: C2 vs C3"; python3 "$E/cmpasm.py" $O/C2.$cc.$cfg.o $O/C3.$cc.$cfg.o
  done
  echo "== $cc -O3: C1 vs the source clightgen takes"; python3 "$E/cmpasm.py" $O/U.$cc.real.o $O/V.$cc.o
  rm -rf var/shimbf; cp -r "$REPO/patch/include" var/shimbf; sed -i 's/unsigned int endfirst; \/\* quickproof.*$/unsigned int endfirst : 1;/' var/shimbf/internal/packet.h
  $c $s -O3 -g0 -fPIC -w $REAL -ffunction-sections -c ossl-repo/crypto/packet.c -o $O/pk_r.$cc.o
  $c $s -O3 -g0 -fPIC -w $REAL -ffunction-sections -c "$REPO/patch/units/packet_ext.c" -o $O/pk_x.$cc.o
  $c $s -O3 -g0 -fPIC -w -DNDEBUG -Ivar/shimbf -I"$REPO/include" -ffunction-sections -c "$REPO/patch/units/packet_ext.c" -o $O/pk_b.$cc.o
  $c $s -O3 -g0 -fPIC -w $SHIM -ffunction-sections -c "$REPO/patch/units/packet_ext.c" -o $O/pk_s.$cc.o
  echo "== $cc -O3: packet.c vs packet_ext.c, real headers"; python3 "$E/cmpasm.py" $O/pk_r.$cc.o $O/pk_x.$cc.o $F
  echo "== $cc -O3: packet.c vs packet_ext.c on the shim with upstream's bit-field"; python3 "$E/cmpasm.py" $O/pk_r.$cc.o $O/pk_b.$cc.o $F
  echo "== $cc -O3: packet.c vs packet_ext.c on the shim: endfirst alone"; python3 "$E/cmpasm.py" $O/pk_r.$cc.o $O/pk_s.$cc.o $F
done
