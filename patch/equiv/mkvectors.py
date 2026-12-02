#!/usr/bin/env python3
"""mkvectors.py DIR: long.txt (long Punycode strings, every insertion position pattern) and l512.txt (labels of 500..520 code points)."""
import random,sys,os
d=sys.argv[1]; random.seed(20261104)
def enc(cps): return ''.join(map(chr,cps)).encode('punycode').decode('ascii')
with open(os.path.join(d,'long.txt'),'w') as f:
    for n in (2,3,5,8,13,100,511,512,513,1000,3000):
        for pat in range(4):
            if pat==0: cps=[random.randint(0x80,0x10FFFF) for _ in range(n)]
            elif pat==1: cps=list(range(0x4E00,0x4E00+n))                       # ascending: appends
            elif pat==2: cps=list(range(0x4E00+n,0x4E00,-1))                    # descending: inserts at the front, the longest shift
            else: cps=[random.choice([0x80,0xFF,0x10FFFF,0xD800]) for _ in range(n)]
            cps=[c if not 0xD800<=c<=0xDFFF else 0xD7FF for c in cps]
            f.write(enc(cps)+'\n')
            if n<=1000:
                f.write('basic-part-'+enc(cps)+'\n')
with open(os.path.join(d,'l512.txt'),'w') as f:
    for n in list(range(505,520))+[1024]:
        for pat in range(3):
            if pat==0: cps=[0x10000+i for i in range(n)]
            elif pat==1: cps=[0x80+i for i in range(n)]
            else: cps=[random.randint(0x80,0x10FFFF) for _ in range(n)]
            cps=[c if not 0xD800<=c<=0xDFFF else 0xD7FF for c in cps]
            f.write(enc(cps)+'\n')
print('ok')
