#!/usr/bin/env bash
# patch/equiv/coverage.sh: replay the final corpus on a coverage build; every changed line of each copy of the code.
# P and V are compiled from separate copies of the source, so their counters stay apart; H shares V's copy.
. "$(dirname "$0")/env.sh"
cd "$W"; D=$W/t/cov; rm -rf $D; mkdir -p $D/p $D/v $D/o; B=$W/build-rel
BIN=${CLANG%/*}
cp "$PUNY" $D/p/punycode.c; cp "$PUNY" $D/v/punycode.c
cp "$REPO/patch/units/packet_ext.c" $D/o/packet_ext.c; cp "$REPO/patch/shim/ossl_shim.c" $D/o/ossl_shim.c
CF="-O1 -g -fprofile-instr-generate -fcoverage-mapping"
# the entry points get their build's name at compile time: a profile record is keyed by the name, and one with the same name
# and shape in P and V would share its counters
nm() { echo "-Dossl_a2ulabel=$1_ossl_a2ulabel -Dossl_punycode_decode=$1_ossl_punycode_decode"; }
PFL=$(nm P) VFL=$(nm V) HFL=$(nm H) PSRC=$D/p/punycode.c VPSRC=$D/v/punycode.c EXTSRC=$D/o/packet_ext.c SHIMSRC=$D/o/ossl_shim.c "$E/mkobjs.sh" $D/obj "$CLANG" "$B" "$CF"
$CLANG $CF $LANEFL -w -I$B/include "$E/replay.c" "$E/fz_script.c" $D/obj/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o $D/replay
LLVM_PROFILE_FILE=$D/r.profraw $D/replay "$@"
# adv.c reaches what the corpus cannot: the in-unit allocator's custom path and BUF_MEM_grow
$CLANG $CF $LANEFL -w -DOPENSSL_BUILDING_OPENSSL -I$B/include -I$B "$E/adv.c" $D/obj/{U,P,V,H}.o $B/libcrypto.a -lpthread -ldl -o $D/adv
LLVM_PROFILE_FILE=$D/a%p.profraw $D/adv mem
LLVM_PROFILE_FILE=$D/b.profraw $D/adv bufmem
$BIN/llvm-profdata merge -o $D/r.profdata $D/*.profraw
$BIN/llvm-cov show $D/replay -instr-profile=$D/r.profdata $D/p/punycode.c $D/v/punycode.c $D/o/packet_ext.c $D/o/ossl_shim.c > $D/lines.txt
$BIN/llvm-cov report $D/replay -instr-profile=$D/r.profdata $D/p/punycode.c $D/v/punycode.c $D/o/packet_ext.c $D/o/ossl_shim.c
python3 - "$D/lines.txt" "$W/ossl-repo/crypto/punycode.c" "$PUNY" <<'PY'
import re,subprocess,sys
lines,up,mine=sys.argv[1:4]
d=subprocess.run(['diff','-U0',up,mine],capture_output=True,text=True).stdout
changed=[]
for m in re.finditer(r'^@@ -\S+ \+(\d+)(?:,(\d+))? @@',d,re.M):
    a=int(m.group(1)); n=int(m.group(2) or 1)
    changed+=list(range(a,a+n))
cur=None; cnt={}
for l in open(lines,errors='replace'):
    m=re.match(r'^(/.*):$',l.rstrip())
    if m: cur=m.group(1); cnt[cur]={}; continue
    m=re.match(r'^\s*(\d+)\|\s*([0-9.]+[kMGT]?)?\s*\|(.*)$',l.rstrip('\n'))
    if m and cur: cnt[cur][int(m.group(1))]=(m.group(2),m.group(3))
for f in cnt:
    if f.endswith('punycode.c'):
        print(f.split('/')[-2],'copy, changed lines of crypto/punycode.c:')
        for n in changed:
            c,t=cnt[f].get(n,(None,''))
            print('  %4d %8s  %s'%(n,c if c else '-',t.strip()[:70]))
    z=[(n,t) for n,(c,t) in sorted(cnt[f].items()) if c=='0']
    print(f.split('/')[-2]+'/'+f.split('/')[-1],'lines never reached:',len(z))
    for n,t in z: print('  %4d  %s'%(n,t.strip()[:80]))
PY
