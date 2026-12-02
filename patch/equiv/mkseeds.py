#!/usr/bin/env python3
import os,sys,struct
out=sys.argv[1]; os.makedirs(out,exist_ok=True)
vec=[b"egbpdaj6bu4bxfgehfvwxn",b"ihqwcrb4cv8a8dqg056pqjye",b"ihqwctvzc91f659drss3x8bo0yb",b"Proprostnemluvesky-uyb24dma41a",
b"4dbcagdahymbxekheh6e0a7fei0b",b"i1baa7eci9glrd9b2ae1bj0hfcgg6iyaf8o0a1dig0cd",b"n8jok5ay5dzabd5bym9f0cm5685rrjetr6pdxa",
b"b1abfaaepdrnnbgefbadotcwatmq2g4l",b"PorqunopuedensimplementehablarenEspaol-fmd56a",b"TisaohkhngthchnitingVit-kjcr8268qyxafd2f1b9g",
b"3B-ww4c5e180e575a65lsy2b",b"-with-SUPER-MONKEYS-pc58ag80a8qai00g7n9n",b"Hello-Another-Way--fc4qua05auwb3674vfr0b",
b"2-u9tlzr9756bt3uc0v",b"MajiKoi5-783gue6qz075azm5e",b"de-jg4avhby1noc0d",b"d9juau41awczczp",b"-> $1.00 <--",
b"a",b"-",b"--",b"-a",b"a-",b"99999999",b"zzzzzzzz",b"0000000",b"a"*600,b"\xff",b"\x80-a",b"a\x80-b",b"\x00"]
hosts=[b"xn--a.b.c",b"xn--e28h.com",b"XN--e28h.com",b"Xn--e28h.com",b"xN--e28h.com",b"xn--",b"XN--",b"XN--.",b".xn--e28h",b"..",b".",b"",
b"xn-",b"xn",b"x",b"xn--99999999.a",b"XN--99999999.a",b"xn--zzzzzzzzzzz",b"a.XN--e28h.b.xN--e28h",b"xn--\xff",b"\xffxn--a",b"xn---",b"XN---",
b"xn--"+b"a"*600,b"XN--"+b"a-"*300,b"xn--a-"+b"99"*50,b"a"*300+b"."+b"XN--e28h",b"xn--ls8h.XN--ls8h.Xn--ls8h.xN--ls8h"]
i=0
def put(b):
    global i
    open(os.path.join(out,'s%04d'%i),'wb').write(b); i+=1
def op(c,ctl,ctl2,s):
    if len(s)>=256: return bytes([c|0x80,ctl,ctl2])+struct.pack('<H',len(s))+s
    return bytes([c,ctl,ctl2,len(s)])+s
for s in vec:
    for ctl in (0,3,4,5,8,12): put(op(1,ctl,3,s))
for s in hosts:
    for ctl in (0,1,3,4,5,8,9,11,14):
        put(op(0,ctl,3,s))
    put(op(0x0e,14,0,s)); put(op(0x0c,14,0,s)); put(op(0x70,4,0,s))
put(b''.join(op(0,3,0,s) for s in hosts[:6])+op(1,4,0,vec[0])+op(0x0e,14,0,hosts[1]))
print(i,'seeds')
# near misses of the ACE prefix: every byte value at each of the 4 positions, in two label positions
pre=b"xn--"
for pos in range(4):
    for v in range(1,256):
        s=bytearray(pre); s[pos]=v
        put(op(0,14,0,bytes(s)+b"a-b.c"))
        put(op(0,14,0,b"a."+bytes(s)+b"e28h"))
# labels of about 512 code points, and long decoder inputs: the boundaries of LABEL_BUF_SIZE
vp=os.path.join(os.path.dirname(os.path.abspath(out)),'..','t','l512.txt')   # mkvectors.py writes it
for l in open(vp).read().split('\n'):
    if l:
        b=l.encode()
        if len(b)<4000:
            put(op(0,14,0,b"xn--"+b)); put(op(0,14,0,b"XN--"+b)); put(op(1,8,0,b)); put(op(1,9,0,b)); put(op(1,10,0,b))
print(i,'seeds with near misses and 512-labels')

# the name-constraint harness: constraints x mailboxes x flags
ncout=os.path.join(os.path.dirname(os.path.abspath(out)),'nc_seed'); os.makedirs(ncout,exist_ok=True)
bases=[b"xn--e28h.com",b"XN--e28h.com",b"Xn--e28h.com",b"xN--e28h.com",b".XN--e28h.com",b"a.XN--e28h.com",b"XN--!!.com",b"XN--",b"XN--.com",b"example.com",b"XN--99999999.com",b"XN--"+b"a"*250,b"xn--"+b"a"*250,b"a"*260,b"XN--a@b-c.com",b"user@XN--e28h.com"]
mail=[b"u@\xf0\x9f\x98\x80.com",b"u@xn--e28h.com",b"u@XN--e28h.com",b"u@example.com",b"nodomain"]
k=0
for b in bases:
    for m in mail:
        for f in (0,1,2,3,4,5,6,7,8,9,16,17):
            l=len(b); ff=f
            if l>=255: ff|=0x80; l=(l+1)//2
            open(os.path.join(ncout,'s%05d'%k),'wb').write(bytes([ff,l,min(len(b),255),len(m)])+b+b[:255]+m); k+=1
print(k,'name-constraint seeds')
