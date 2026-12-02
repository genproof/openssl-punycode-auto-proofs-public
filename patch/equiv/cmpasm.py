#!/usr/bin/env python3
"""cmpasm.py A.o B.o [FUNCTION...]: per-function comparison of normalised disassembly (addresses, relocs normalised)."""
import re,subprocess,sys
def funcs(o):
    t=subprocess.run(['objdump','-d','-r','--no-show-raw-insn',o],capture_output=True,text=True).stdout
    fs={};cur=None;base=0
    for l in t.split('\n'):
        m=re.match(r'^([0-9a-f]+) <(.+)>:$',l)
        if m:
            cur=m.group(2);base=int(m.group(1),16);fs[cur]=[];continue
        if cur is None: continue
        m=re.match(r'^\s+([0-9a-f]+):\s+(.*)$',l)
        if m:
            ins=re.sub(r'\s+',' ',m.group(2)).strip()
            # internal jump targets -> offset from function start, drop symbolised text
            def fix(mm):
                return '%x'%(int(mm.group(1),16)-base)
            ins=re.sub(r'\b([0-9a-f]+) <[^>]*>',lambda mm:fix(mm),ins)
            ins=re.sub(r'\.rodata(\.[\w.]*)?(\+0x[0-9a-f]+)?','.rodata',ins)
            ins=re.sub(r'\.LC\d+','.LC',ins)
            fs[cur].append(ins)
        else:
            m=re.match(r'^\s+[0-9a-f]+: (R_\S+)\s+(\S+)',l)
            if m:
                sym=re.sub(r'[-+]0x[0-9a-f]+$','',m.group(2))
                sym=re.sub(r'\.rodata(\.[\w.]*)?','.rodata',sym); sym=re.sub(r'\.LC\d+','.LC',sym)
                fs[cur].append('  reloc %s %s'%(m.group(1),sym))
    return fs
a=funcs(sys.argv[1]);b=funcs(sys.argv[2])
for f in sys.argv[3:] or sorted(set(a)|set(b)):
    if f not in a or f not in b:
        print('  %-28s only in %s'%(f,'B' if f not in a else 'A'));continue
    if a[f]==b[f]:
        print('  %-28s identical (%d lines)'%(f,len(a[f])))
    else:
        print('  %-28s DIFFERENT (%d vs %d lines)'%(f,len(a[f]),len(b[f])))
