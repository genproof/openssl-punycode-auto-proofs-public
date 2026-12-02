/* t32.c: freestanding i386 lockstep of O (upstream on the shim) and V (the patched build): no libc, raw syscalls.  They must agree: on
 * D1's trigger V against O on lowercase prefixes, and everywhere in the c2 lane (LANE_C2). */
typedef unsigned int size_t;
int O_ossl_a2ulabel(const char *, char *, size_t);
int V_ossl_a2ulabel(const char *, char *, size_t);
int O_ossl_punycode_decode(const char *, const size_t, unsigned int *, unsigned int *);
int V_ossl_punycode_decode(const char *, const size_t, unsigned int *, unsigned int *);
static long sys3(long n, long a, long b, long c)
{ long r; __asm__ volatile("int $0x80" : "=a"(r) : "a"(n), "b"(a), "c"(b), "d"(c) : "memory"); return r; }
static void wr(const char *s) { int n = 0; while (s[n]) n++; sys3(4, 1, (long)s, n); }
static void wn(unsigned long v) { char b[24]; int i = 23; b[i] = 0; do { b[--i] = '0' + v % 10; v /= 10; } while (v); wr(b + i); }
static void bye(int c) { sys3(1, c, 0, 0); for (;;) ; }
static char heap[1 << 16]; static unsigned hp;
void *V_malloc(size_t n) { void *p = heap + hp; hp += (n + 7) & ~7u; if (hp > sizeof heap - 64) hp = 0; return p; }
void V_free(void *p) { (void)p; }
static int eq(const void *a, const void *b, unsigned n) { const unsigned char *x = a, *y = b; while (n--) if (*x++ != *y++) return 0; return 1; }
static void fill(void *a, int c, unsigned n) { unsigned char *x = a; while (n--) *x++ = c; }
static void cp(void *d, const void *s, unsigned n) { unsigned char *x = d; const unsigned char *y = s; while (n--) *x++ = *y++; }
static unsigned long dec_n, a2u_n;
static const char AL[] = { '-', 'a', 'b', 'z', 'A', 'Z', '0', '9', (char)0x80, (char)0xFF, '.', 'x', 'n', 'X', 'N' };
void _start(void)
{
    static unsigned a[2][24]; static char o[2][64], s[16]; int L, i; unsigned long v, tot = 1;
    for (L = 0; L <= 6; L++, tot *= 15)
        for (v = 0; v < tot; v++) {
            unsigned long t = v; unsigned cap; int k;
            for (i = 0; i < L; i++) { s[i] = AL[t % 15]; t /= 15; }
            s[L] = 0;
            for (cap = 0; cap <= 8; cap += 2) {
                int r[2]; unsigned ol[2];
                for (k = 0; k < 2; k++) { fill(a[k], 0xA5, sizeof a[k]); ol[k] = cap; }
                r[0] = O_ossl_punycode_decode(s, L, a[0], &ol[0]); r[1] = V_ossl_punycode_decode(s, L, a[1], &ol[1]);
                dec_n++;
                if (r[0] != r[1] || ol[0] != ol[1] || !eq(a[0], a[1], sizeof a[0])) { wr("DIFF decode\n"); bye(1); }
            }
            /* a2ulabel: with the prefix forms in front, and the same string as it is */
            { static const char *P[] = { "", "xn--", "XN--", "Xn--", "xN--" }; int p;
              for (p = 0; p < 5; p++) {
                unsigned pl = p ? 4 : 0; size_t ols[] = { 0, 1, 2, 3, 5, 8, 13, 40 }; int q;
                static char in[32], nb[32]; int j, flag = 0;
                cp(in, P[p], pl); cp(in + pl, s, L + 1);
                cp(nb, in, pl + L + 1);
#ifndef LANE_C2
                for (j = 0; j + 3 < (int)(pl + L); j++)
                    if ((j == 0 || in[j-1] == '.') && (in[j]=='x'||in[j]=='X') && (in[j+1]=='n'||in[j+1]=='N') && in[j+2]=='-' && in[j+3]=='-') { flag = 1; nb[j]='x'; nb[j+1]='n'; }
#else
                (void)j; (void)flag;
#endif
                for (q = 0; q < 8; q++) {
                    int r0, r1;
                    fill(o[0], 0x5A, 64); fill(o[1], 0x5A, 64);
                    r0 = O_ossl_a2ulabel(nb, o[0] + 8, ols[q]); r1 = V_ossl_a2ulabel(in, o[1] + 8, ols[q]);
                    a2u_n++;
                    if (r0 != r1 || !eq(o[0], o[1], 64)) { wr("DIFF a2ulabel\n"); bye(1); }
                }
              } }
        }
    wr("i386: decode calls "); wn(dec_n); wr(", a2ulabel calls "); wn(a2u_n); wr(": O = V\n");
    bye(0);
}
