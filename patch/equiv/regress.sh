#!/usr/bin/env bash
# patch/equiv/regress.sh: the fast regression checks.
#  1. crypto/punycode.c is upstream's after patch/osslpatch.py, packet_ext.c is what extract.py writes (the whole file);
#  2. a debug build dies with upstream's message on out == NULL and on outlen == 0: the same file:line;
#  3. the WPACKET layout of the shim is the real header's: sizes, offsets, the byte of endfirst;
#  4. the patched library's object exports upstream's two symbols and nothing else, and a shared libcrypto built from each
#     library has the same defined and undefined dynamic symbols.
set -eu
. "$(dirname "$0")/env.sh"
cd "$W"; D=t/regress; rm -rf $D; mkdir -p $D/u/crypto $D/p/crypto
cp ossl-repo/crypto/punycode.c $D/p/crypto/punycode.c; (cd $D/p && python3 "$REPO/patch/osslpatch.py")
cmp $D/p/crypto/punycode.c "$REPO/crypto/punycode.c"; echo "1. crypto/punycode.c reproduces"
python3 "$REPO/patch/extract.py" --check "$W/ossl-repo"
cp -r "$REPO/patch" $D/patch; python3 $D/patch/extract.py "$W/ossl-repo" > /dev/null; cmp $D/patch/units/packet_ext.c "$REPO/patch/units/packet_ext.c"; echo "1. packet_ext.c reproduces, whole file"
cat > $D/call.c <<'C'
#include <stdio.h>
#include <string.h>
int ossl_a2ulabel(const char *in, char *out, size_t outlen);
int main(int c, char **v) { char b[8]; printf("ret %d\n", ossl_a2ulabel("host", !strcmp(v[1], "null") ? NULL : b, !strcmp(v[1], "zero") ? 0 : 8)); return 0; }
C
B=$W/build-dbg; DBG=$(real_flags "$B"); DBG=${DBG/-DNDEBUG /}
cp ossl-repo/crypto/punycode.c $D/u/crypto/punycode.c
for v in u p; do (cd $D/$v && gcc -std=gnu17 -g -O0 -w $DBG -c crypto/punycode.c -o p.o); gcc -std=gnu17 -g -O0 -w $D/call.c $D/$v/p.o $B/libcrypto.a -lpthread -ldl -o $D/$v/call; done
for a in null zero; do
  set +e; ru=$($D/u/call $a 2>&1); cu=$?; rp=$($D/p/call $a 2>&1); cp_=$?; set -e
  [ "$ru" = "$rp" ] && [ $cu = $cp_ ] || { echo "2. DIFFERENT on $a: [$ru] $cu / [$rp] $cp_"; exit 1; }
  echo "2. debug build, $a: same message and status ($cu): $ru"
done
cat > $D/layout.c <<'C'
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#ifdef REALHDR
#include "internal/cryptlib.h"
#else
#include <stdint.h>
#endif
#include "internal/packet.h"
#define O(t, f) printf(" %s=%zu", #f, offsetof(t, f))
int main(void)
{
    WPACKET p; size_t i;
    printf("WPACKET %zu", sizeof(WPACKET)); O(WPACKET, buf); O(WPACKET, staticbuf); O(WPACKET, curr); O(WPACKET, written); O(WPACKET, maxsize); O(WPACKET, subs);
    printf(" WPACKET_SUB %zu", sizeof(WPACKET_SUB)); O(WPACKET_SUB, parent); O(WPACKET_SUB, packet_len); O(WPACKET_SUB, lenbytes); O(WPACKET_SUB, pwritten); O(WPACKET_SUB, flags);
    printf(" BUF_MEM %zu", sizeof(BUF_MEM));
    memset(&p, 0, sizeof p); p.endfirst = 1;
    for (i = 0; i < sizeof p; i++) if (((unsigned char *)&p)[i]) printf(" endfirst@%zu=%u", i, ((unsigned char *)&p)[i]);
    printf("\n");
    return 0;
}
C
R=$W/build-rel
gcc -std=gnu17 -w -DREALHDR -DNDEBUG -DOPENSSL_BUILDING_OPENSSL -I$R/include -I$R $D/layout.c -o $D/lr
gcc -std=gnu17 -w -DNDEBUG -I"$REPO/patch/include" -I"$REPO/include" $D/layout.c -o $D/ls
[ "$($D/lr)" = "$($D/ls)" ] || { echo "3. layout DIFFERENT"; $D/lr; $D/ls; exit 1; }
echo "3. layout identical: $($D/ls)"
want="ossl_a2ulabel ossl_punycode_decode"
got=$(nm --defined-only --extern-only "$W/t/lib/patched.o" | awk '{print $3}' | sort | tr '\n' ' ' | sed 's/ $//')
[ "$got" = "$want" ] || { echo "4. the patched object exports: $got"; exit 1; }
echo "4. the patched object exports: $got"
L=$W/t/regress/ld; mkdir -p "$L"
(cd "$W/build-rel" && perl util/mkdef.pl --ordinals util/libcrypto.num --name libcrypto --OS linux > "$L/libcrypto.ld")
for v in rel pat; do
  gcc -shared -o "$L/$v.so" -Wl,--whole-archive "$W/build-$v/libcrypto.a" -Wl,--no-whole-archive -Wl,--version-script="$L/libcrypto.ld" -lpthread -ldl
  nm -D --defined-only "$L/$v.so" | awk '{print $2,$3}' | sort > "$L/$v.def"
  nm -D --undefined-only "$L/$v.so" | awk '{print $NF}' | sort -u > "$L/$v.und"
done
cmp "$L/rel.def" "$L/pat.def"; cmp "$L/rel.und" "$L/pat.und"
echo "4. shared libcrypto: the same $(wc -l < "$L/rel.def") defined symbols, and the same undefined ones"
