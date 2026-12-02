/* adv.c: adversarial cases that the fuzzers do not reach by construction.
 *  allocfail   every subset of the first 12 allocator calls fails, in a fresh thread (the error state, thread-local
 *              machinery and the report itself allocate there): U and P must agree on everything
 *  mem         the in-unit allocator against crypto/mem.c: custom allocators, allow_customize, each in a fresh process
 *  bufmem      the in-unit BUF_MEM_grow against crypto/buffer/buffer.c, and WPACKET_memcpy over a BUF_MEM
 *  alias       decode with the input inside the output array, and *pout_length inside the array
 *  aliasa2u    a2ulabel with in and out overlapping (memcpy overlap: undefined upstream; U vs P must still agree)
 *  crash       NULL in, NULL pDecoded with a nonzero bound, NULL pout_length: same fate in each build
 *  long FILE   lines of Punycode from a file: bounds n-1, n, n+1 on arrays far larger than the fuzzers reach
 *  label512    a2ulabel on labels of exactly 511, 512, 513 code points
 */
#include "core.h"
#include <openssl/buffer.h>
#include "internal/packet.h"
#include <pthread.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
#include <sys/mman.h>
#include <stdio.h>

static char serA[4096], serB[4096];
struct job { a2u_fn f; const char *in; unsigned long mask; char *ser; };
static void ser(const struct res *r, char *o)
{
    int i; size_t k = 0;
    k += sprintf(o + k, "ret=%d failed=%d n=%zu ", r->ret, r->failed, r->n);
    for (i = 0; (size_t)i < r->n; i++) k += sprintf(o + k, "%02x", r->buf[i]);
    k += sprintf(o + k, " trace:");
    for (i = 0; i < r->ntr; i++) k += sprintf(o + k, " %c%zu@%s:%d", r->tr[i].op, r->tr[i].size, r->tr[i].file ? r->tr[i].file : "-", r->tr[i].line);
    k += sprintf(o + k, " errs:");
    for (i = 0; i < r->nerr; i++) k += sprintf(o + k, " %lx@%s:%d", r->err[i].code, r->err[i].file ? r->err[i].file : "-", r->err[i].line);
}
static void *th(void *a)
{
    struct job *j = a; struct res r;
    run_a2u(j->f, j->in, strlen(j->in), 0, 16, 16, NULL, j->mask, &r);
    ser(&r, j->ser);
    res_free(&r);
    return NULL;
}
static void spawn(a2u_fn f, const char *in, unsigned long m, char *o)
{
    struct job j = { f, in, m, o }; pthread_t t;
    pthread_create(&t, NULL, th, &j); pthread_join(t, NULL);
}
static int allocfail(void)
{
    static const char *IN[] = { "ab", "xn--e28h.x", "xn--!!" };
    unsigned long m; int k; unsigned long n = 0, withfail = 0; int maxtr = 0;
    for (k = 0; k < 3; k++) spawn(U_ossl_a2ulabel, IN[k], 1, serA);     /* process-wide one-off set-up out of the way */
    for (k = 0; k < 3; k++)
        for (m = 0; m < 4096; m++) {
            spawn(U_ossl_a2ulabel, IN[k], m, serA);
            spawn(P_ossl_a2ulabel, IN[k], m, serB);
            if (strcmp(serA, serB)) { printf("DIFF mask=%lx in=%s\n U %s\n P %s\n", m, IN[k], serA, serB); return 1; }
            n++; if (strstr(serA, "failed=1")) withfail++;
        }
    printf("allocfail: %lu fresh-thread runs per build (%lu with a failed allocation): U = P in result, buffer, full trace with file:line, error queue\n", n, withfail);
    (void)maxtr;
    return 0;
}

static int alias(void)
{
    static const char AL[] = { '-', 'a', 'b', 'z', 'A', '9', (char)0x80, 'q' };
    static const dec_fn D[4] = { U_ossl_punycode_decode, P_ossl_punycode_decode, V_ossl_punycode_decode, H_ossl_punycode_decode };
    static const unsigned OFF[] = { 0, 1, 2, 3, 4, 5, 7, 8, 12, 16, 20 };
    unsigned long v, tot = 1, n = 0; int L, i, k; size_t o;
    for (L = 1; L <= 7; L++) {
        tot *= 8;
        for (v = 0; v < tot; v++)
            for (o = 0; o < sizeof OFF / sizeof OFF[0]; o++) {
                static unsigned arr[4][32]; unsigned ol[4]; int r[4]; unsigned long t = v;
                for (k = 0; k < 4; k++) {
                    for (i = 0; i < 32; i++) arr[k][i] = 0x11111111u * (unsigned)(i & 7);
                    t = v;
                    for (i = 0; i < L; i++) { ((char *)arr[k])[OFF[o] + i] = AL[t % 8]; t /= 8; }
                    ol[k] = 16;
                    r[k] = D[k]((char *)arr[k] + OFF[o], L, arr[k], &ol[k]);
                }
                n++;
                for (k = 1; k < 4; k++)
                    if (r[k] != r[0] || ol[k] != ol[0] || memcmp(arr[k], arr[0], sizeof arr[0])) { printf("DIFF alias v=%lu L=%d off=%u k=%d\n", v, L, OFF[o], k); return 1; }
            }
    }
    /* *pout_length is a cell of the array */
    for (L = 1; L <= 6; L++) {
        tot = 1; for (i = 0; i < L; i++) tot *= 8;
        for (v = 0; v < tot; v++) {
            int cell;
            for (cell = 0; cell < 8; cell++) {
                static unsigned arr[4][16]; char s[8]; int r[4]; unsigned long t = v;
                for (i = 0; i < L; i++) { s[i] = AL[t % 8]; t /= 8; }
                for (k = 0; k < 4; k++) {
                    memset(arr[k], 0x33, sizeof arr[k]);
                    arr[k][cell] = 6;
                    r[k] = D[k](s, L, arr[k], &arr[k][cell]);
                }
                n++;
                for (k = 1; k < 4; k++)
                    if (r[k] != r[0] || memcmp(arr[k], arr[0], sizeof arr[0])) { printf("DIFF pout alias v=%lu L=%d cell=%d\n", v, L, cell); return 1; }
            }
        }
    }
    printf("alias: %lu overlapping decode calls: U = P = V = H, whole array\n", n);
    return 0;
}

static int aliasa2u(void)
{
    static const a2u_fn F[4] = { U_ossl_a2ulabel, P_ossl_a2ulabel, H_ossl_a2ulabel, V_ossl_a2ulabel };
    static const char *IN[] = { "abcdefgh.ijklmnop.q", "xn--e28h.com", "a.xn--e28h.b", "xn--a-.b", "abc" };
    int d, s, k; unsigned long n = 0, vdiff = 0;
    for (s = 0; s < 5; s++)
        for (d = -6; d <= 6; d++) {
            static char b[4][96]; int r[4];
            for (k = 0; k < 4; k++) {
                memset(b[k], 0x5A, sizeof b[k]);
                strcpy(b[k] + 32, IN[s]);
                r[k] = F[k](b[k] + 32, b[k] + 32 + d, 40);
            }
            n++;
            if (r[1] != r[0] || memcmp(b[1], b[0], sizeof b[0])) { printf("DIFF U vs P overlap s=%d d=%d\n", s, d); return 1; }
            if (r[2] != r[3] || memcmp(b[2], b[3], sizeof b[0])) { printf("DIFF H vs V overlap s=%d d=%d\n", s, d); return 1; }
            if (r[3] != r[0] || memcmp(b[3], b[0], sizeof b[0])) vdiff++;
        }
    printf("aliasa2u: %lu overlapping calls: U = P and V = H; the framework's memcpy and glibc's differ on %lu (memcpy overlap: undefined in upstream)\n", n, vdiff);
    return 0;
}

static int fate(void (*fn)(int), int k)
{
    pid_t p = fork(); int st;
    if (p == 0) { signal(SIGSEGV, SIG_DFL); fn(k); _exit(0); }
    waitpid(p, &st, 0);
    return WIFSIGNALED(st) ? WTERMSIG(st) : 1000 + WEXITSTATUS(st);
}
static const a2u_fn A4[4] = { U_ossl_a2ulabel, P_ossl_a2ulabel, V_ossl_a2ulabel, H_ossl_a2ulabel };
static const dec_fn D4[4] = { U_ossl_punycode_decode, P_ossl_punycode_decode, V_ossl_punycode_decode, H_ossl_punycode_decode };
static void c_nullin(int k) { char b[8]; A4[k](NULL, b, 8); }
static void c_nullout(int k) { unsigned o = 4; D4[k]("a-b", 3, NULL, &o); }
static void c_nulloutnb(int k) { unsigned o = 4; D4[k]("b", 1, NULL, &o); }
static void c_nullolen(int k) { unsigned a[4]; D4[k]("a", 1, a, NULL); }
static void c_nullenc(int k) { unsigned a[4], o = 4; D4[k](NULL, 1, a, &o); }
static void c_nullenc0(int k) { unsigned a[4], o = 4; int r = D4[k](NULL, 0, a, &o); _exit(r == 1 && o == 0 ? 0 : 3); }
static void c_cap0null(int k) { unsigned o = 0; int r = D4[k]("b", 1, NULL, &o); _exit(r == 0 ? 0 : 3); }
/* the guard on enc_len: no read happens, so a short buffer with a huge length is a fair test of it */
static void c_big(int k) { unsigned a[4], o = 4; int r = D4[k]("a", 0xFFFFFFFFu, a, &o); _exit(r == 0 && o == 4 ? 0 : 3); }
static void c_bigger(int k) { unsigned a[4], o = 4; int r = D4[k]("a", (size_t)-1, a, &o); _exit(r == 0 && o == 4 ? 0 : 3); }
static int crash(void)
{
    static const struct { const char *n; void (*f)(int); } C[] = {
        { "a2ulabel(NULL, b, 8)", c_nullin }, { "decode(\"a-b\", NULL, 4)", c_nullout }, { "decode(\"b\", NULL, 4)", c_nulloutnb },
        { "decode(.., pout_length NULL)", c_nullolen }, { "decode(NULL, 1, ..)", c_nullenc }, { "decode(NULL, 0, ..)", c_nullenc0 },
        { "decode(\"b\", NULL, 0)", c_cap0null }, { "decode(.., UINT_MAX, ..)", c_big }, { "decode(.., SIZE_MAX, ..)", c_bigger } };
    size_t i; int k, bad = 0;
    for (i = 0; i < sizeof C / sizeof C[0]; i++) {
        int f[4];
        for (k = 0; k < 4; k++) f[k] = fate(C[i].f, k);
        printf("crash: %-30s U %d P %d V %d H %d%s\n", C[i].n, f[0], f[1], f[2], f[3], (f[0] == f[1] && f[1] == f[2] && f[2] == f[3]) ? "" : "  DIFFERENT");
        bad |= !(f[0] == f[1] && f[1] == f[2] && f[2] == f[3]);
    }
    return bad;
}

static int longf(const char *fn)
{
    FILE *f = fopen(fn, "r"); static char line[1 << 22]; unsigned long n = 0, maxn = 0;
    while (fgets(line, sizeof line, f)) {
        size_t l = strlen(line); unsigned cnt, ok = 0; unsigned *t; int r; unsigned o;
        if (l && line[l - 1] == '\n') line[--l] = 0;
        t = malloc((l + 2) * sizeof(unsigned)); o = (unsigned)l + 2;
        r = V_ossl_punycode_decode(line, l, t, &o); free(t);
        cnt = r == 1 ? o : 0;
        if (cnt > maxn) maxn = cnt;
        { unsigned ds[] = { cnt ? cnt - 1 : 0, cnt, cnt + 1, cnt / 2 }; int i;
          for (i = 0; i < 4; i++) { unsigned *pre = malloc((ds[i] + 1) * sizeof(unsigned)); unsigned j; for (j = 0; j < ds[i]; j++) pre[j] = 0xA5000000u ^ j;
              check_dec(line, l, 0, ds[i], ds[i], pre, NULL); free(pre); n++; ok++; }
          /* a bound far above what is written, the largest the type holds: the array only needs what the input can fill */
          check_dec(line, l, 0, 0xFFFFFFFFu, l + 2, NULL, NULL); n++;
          check_dec(line, l, 0, 0xFFFFFFFEu, l + 2, NULL, NULL); n++; }
        (void)ok;
    }
    printf("long: %lu calls, up to %lu code points: U = P = V = H, whole array\n", n, maxn);
    return 0;
}

static int label512(const char *fn)
{
    FILE *f = fopen(fn, "r"); static char line[1 << 16]; static unsigned char pre[1 << 15]; unsigned long n = 0; int i;
    memset(pre, 0x5A, sizeof pre);
    while (fgets(line, sizeof line, f)) {
        size_t l = strlen(line); static const char *P[] = { "xn--", "XN--", "Xn--", "xN--" }; static char s[1 << 16]; int p;
        if (l && line[l - 1] == '\n') line[--l] = 0;
        for (p = 0; p < 4; p++) {
            size_t ol[] = { 0, 1, 255, 256, 511, 512, 1023, 1024, 2047, 2048, 2049, 4096, 8192 };
            memcpy(s, P[p], 4); strcpy(s + 4, line);
            for (i = 0; i < 13; i++) { check_a2u(s, l + 4, 0, ol[i], ol[i], pre, 0, NULL); n++; }
        }
    }
    printf("label512: %lu calls (%lu with a prefix not in lowercase): every check holds\n", n, st_flag);
    return 0;
}

/* every order of labels that fill the buffer (result 0), do not decode (-1) and decode to a code point above
   0x10FFFF (-1 from the inner loop), in both cases of the prefix, at every outlen, with and without a failed allocation */
static int labels3(void)
{
    static const char *L[] = { "abcdefgh", "xn--e28h", "XN--e28h", "xn--e-*", "XN--e-*", "xn--e-Oy65t", "XN--e-Oy65t",
                               "xn--99999a", "Xn--99999a", "xn--e-999", "", "xn--", "XN--" };
#define NL (sizeof L / sizeof L[0])
    static unsigned char pre[128];
    size_t a, b, c, o; unsigned long n = 0; int m;
    char s[96];
    memset(pre, 0x5A, sizeof pre);
    for (a = 0; a < NL; a++) for (b = 0; b < NL; b++) for (c = 0; c < NL; c++)
        for (o = 0; o <= 44; o++) for (m = 0; m < 2; m++) {
            int l = sprintf(s, "%s.%s.%s", L[a], L[b], L[c]);
            check_a2u(s, (size_t)l, 0, o, o, pre, (unsigned long)m, NULL); n++;
        }
    printf("labels3: %lu calls on 3-label names (results -1/0/1: %lu/%lu/%lu, %lu with a prefix not in lowercase): every check holds\n", n, st_ok[0], st_ok[1], st_ok[2], st_flag);
    return 0;
}

/* one insertion at position 0 shifts the whole basic part: lengths across 2^16 and 2^24 */
static int bigshift(void)
{
    static const size_t N[] = { 65534, 65535, 65536, 65537, (1u << 20) + 3, (1u << 24) - 1, (1u << 24), (1u << 24) + 1 };
    size_t k; int d;
    for (k = 0; k < sizeof N / sizeof N[0]; k++) {
        size_t n = N[k] + 2; char *s = malloc(n + 1); unsigned *arr[4]; unsigned ol[4]; int r[4];
        memset(s, 'q', N[k]); s[N[k]] = '-'; s[N[k] + 1] = 'a';
        for (d = 0; d < 4; d++) {
            size_t i;
            arr[d] = malloc((N[k] + 8) * sizeof(unsigned));
            for (i = 0; i < N[k] + 8; i++) arr[d][i] = 0xA5000000u ^ (unsigned)i;
            ol[d] = (unsigned)N[k] + 1;
            r[d] = D4[d](s, n, arr[d], &ol[d]);
        }
        for (d = 1; d < 4; d++)
            if (r[d] != r[0] || ol[d] != ol[0] || memcmp(arr[d], arr[0], (N[k] + 8) * sizeof(unsigned))) { printf("DIFF bigshift n=%zu\n", N[k]); return 1; }
        printf("bigshift: %zu elements shifted: ret %d, count %u, first %x, second %x: U = P = V = H, whole array\n", N[k], r[0], ol[0], arr[0][0], arr[0][1]);
        for (d = 0; d < 4; d++) free(arr[d]);
        free(s);
    }
    return 0;
}

/* no read or write outside the objects in the -O3 code, where the loop of typed copies is vectorised: every object flush against a
   PROT_NONE page, at its end and then at its start.  A stray access kills the process. */
static unsigned char *fenced(size_t sz)
{
    size_t pg = (size_t)sysconf(_SC_PAGESIZE), rw = (sz + pg - 1) / pg * pg;
    unsigned char *m = mmap(NULL, rw + 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    mprotect(m, pg, PROT_NONE); mprotect(m + pg + rw, pg, PROT_NONE);
    return m + pg;
}
static int guard(const char *fn)
{
    static const char *SM[] = { "", "x", "X", "xn", "XN", "xn-", "XN-", "xn--", "XN--", "Xn--a", "xN--e28h", "a.XN--", "a.XN-", "a.X", "XN--.", "x.", "." };
    size_t pg = (size_t)sysconf(_SC_PAGESIZE), R = 1 << 20; unsigned long n = 0;
    unsigned char *ib = fenced(R), *ob = fenced(R), *cb = fenced(R);
    FILE *f = fopen(fn, "r"); static char line[1 << 18]; size_t i; int k;
    (void)pg;
    /* a2ulabel: the NUL is the last octet before the fence; the buffer ends at the fence */
    for (i = 0; i < sizeof SM / sizeof SM[0]; i++) {
        size_t l = strlen(SM[i]), o;
        char *in = (char *)ib + R - (l + 1);
        memcpy(in, SM[i], l + 1);
        for (o = 1; o <= 16; o++) for (k = 0; k < 4; k++) {
            char *out = (char *)ob + R - o; memset(out, 0x5A, o); A4[k](in, out, o); n++;
            out = (char *)ob; memset(out, 0x5A, o); A4[k](in, out, o); n++;
        }
    }
    /* decode: the input ends at the fence with no NUL; the array ends at the fence and then starts at it */
    while (fgets(line, sizeof line, f)) {
        size_t l = strlen(line); char *in; unsigned cnt, ol; unsigned *t; int r;
        if (l && line[l - 1] == '\n') line[--l] = 0;
        in = (char *)ib + R - l; memcpy(in, line, l);
        t = (unsigned *)cb; ol = (unsigned)(R / 4); r = V_ossl_punycode_decode(in, l, t, &ol); cnt = r == 1 ? ol : 0;
        for (k = 0; k < 4; k++) {
            unsigned *a = (unsigned *)(cb + R) - cnt, *b = (unsigned *)cb, o1 = cnt, o2 = cnt;
            unsigned *ref = malloc((cnt + 1) * sizeof(unsigned));
            memset(a, 0x33, cnt * sizeof(unsigned));
            r = D4[k](in, l, a, &o1); memcpy(ref, a, cnt * sizeof(unsigned));
            memset(b, 0x33, cnt * sizeof(unsigned));
            if (D4[k](in, l, b, &o2) != r || o1 != o2 || memcmp(b, ref, cnt * sizeof(unsigned))) { printf("DIFF guard\n"); return 1; }
            free(ref); n += 2;
        }
    }
    printf("guard: %lu calls with every object flush against a PROT_NONE page: no stray access in U, P, V, H\n", n);
    return 0;
}

/* mem: the same calls on crypto/mem.c and on the unit's copy, each in a fresh process; the logs must be equal */
typedef void *(*mf)(size_t, const char *, int);
typedef void *(*rf)(void *, size_t, const char *, int);
typedef void (*ff)(void *, const char *, int);
struct ifc { int (*set)(mf, rf, ff); void *(*mal)(size_t, const char *, int); void *(*zal)(size_t, const char *, int); void (*fre)(void *, const char *, int); };
int V_CRYPTO_set_mem_functions(mf, rf, ff);
void *V_CRYPTO_malloc(size_t, const char *, int);
void *V_CRYPTO_zalloc(size_t, const char *, int);
void V_CRYPTO_free(void *, const char *, int);
static FILE *lg; static int mret = 1;
static void *lm(size_t n, const char *f, int l) { fprintf(lg, "m %zu %s %d\n", n, f, l); return mret ? malloc(n) : NULL; }
static void *lr(void *p, size_t n, const char *f, int l) { fprintf(lg, "r %d %zu %s %d\n", p != NULL, n, f, l); return realloc(p, n); }
static void lf(void *p, const char *f, int l) { fprintf(lg, "f %d %s %d\n", p != NULL, f, l); free(p); }
static void scen(const struct ifc *I, int k)
{
    void *p; size_t i; int z = 1;
    switch (k) {
    case 0: /* the first real allocation closes customisation */
        fprintf(lg, "set %d\n", I->set(lm, lr, lf)); mret = 1; p = I->mal(8, "x.c", 1); I->fre(p, "x.c", 2); fprintf(lg, "set %d\n", I->set(lm, lr, lf)); break;
    case 1: p = I->mal(8, "x.c", 3); fprintf(lg, "p %d\n", p != NULL); I->fre(p, "x.c", 4); fprintf(lg, "set %d\n", I->set(lm, lr, lf)); break;
    case 2: p = I->mal(0, "x.c", 5); fprintf(lg, "p %d\n", p != NULL); fprintf(lg, "set %d\n", I->set(lm, lr, lf)); p = I->mal(16, "x.c", 6); I->fre(p, "x.c", 7); break;
    case 3: fprintf(lg, "set %d\n", I->set(NULL, NULL, NULL)); p = I->zal(0, "x.c", 8); fprintf(lg, "p %d\n", p != NULL); fprintf(lg, "set %d\n", I->set(lm, NULL, NULL)); p = I->zal(24, "x.c", 9);
        for (i = 0; i < 24; i++) z &= ((unsigned char *)p)[i] == 0; fprintf(lg, "zero %d\n", z); I->fre(p, "x.c", 10); break;
    case 4: /* a custom allocator that refuses a size of 0, and free(NULL), both reach it (a hook that fails for num > 0 is fz_script's: the report differs) */
        I->set(lm, lr, lf); mret = 0; p = I->mal(0, "x.c", 12); fprintf(lg, "p %d\n", p != NULL); I->fre(NULL, "x.c", 13); break;
    case 5: I->set(NULL, NULL, lf); p = I->mal(8, "x.c", 14); I->fre(p, "x.c", 15); fprintf(lg, "set %d\n", I->set(lm, NULL, NULL)); break;
    }
}
static int one_scen(const struct ifc *I, int k, char *buf, size_t cap)
{
    int fd[2]; pid_t q; ssize_t n; size_t got = 0; int st;
    if (pipe(fd)) return -1;
    q = fork();
    if (q == 0) { close(fd[0]); alarm(20); lg = fdopen(fd[1], "w"); setvbuf(lg, NULL, _IOLBF, 0); scen(I, k); fclose(lg); exit(0); }
    close(fd[1]);
    while ((n = read(fd[0], buf + got, cap - 1 - got)) > 0) got += (size_t)n;
    buf[got] = 0; close(fd[0]); waitpid(q, &st, 0);
    return st;
}
static int mem(void)
{
    static const struct ifc R = { (int (*)(mf, rf, ff))CRYPTO_set_mem_functions, CRYPTO_malloc, CRYPTO_zalloc, CRYPTO_free };
    static const struct ifc V = { V_CRYPTO_set_mem_functions, V_CRYPTO_malloc, V_CRYPTO_zalloc, V_CRYPTO_free };
    static char a[4096], b[4096]; int k;
    for (k = 0; k < 6; k++) {
        int sa = one_scen(&R, k, a, sizeof a), sb = one_scen(&V, k, b, sizeof b);
        if (sa != sb || strcmp(a, b)) { printf("DIFF mem scenario %d (status %d, %d)\n--- upstream\n%s--- unit\n%s", k, sa, sb, a, b); return 1; }
    }
    printf("mem: 6 scenarios in fresh processes: crypto/mem.c and the unit log the same calls and results\n");
    return 0;
}

/* bufmem: BUF_MEM_grow on every small state, upstream against V (default allocator) and H (custom allocator, traced) */
size_t V_BUF_MEM_grow(BUF_MEM *, size_t);
size_t H_BUF_MEM_grow(BUF_MEM *, size_t);
int V_WPACKET_memcpy(void *, const void *, size_t);
static unsigned long buf_fail;   /* failure mask: the growth's allocation fails */
static size_t runbuf(size_t (*g)(BUF_MEM *, size_t), size_t L, size_t M, unsigned long fl, int nodata, size_t len, BUF_MEM *o, unsigned char *bytes, int tr_on, struct res *r)
{
    size_t i, ret; BUF_MEM b;
    memset(&b, 0, sizeof b);
    b.length = L; b.max = M; b.flags = fl; b.data = nodata ? NULL : malloc(M ? M : 1);
    if (b.data) for (i = 0; i < M; i++) b.data[i] = (char)(0xA0 + i);
    ntr = 0; alloc_idx = 0; fail_at = buf_fail; failed_one = 0; first_fail_ev = -1; tracing = tr_on;
    ret = g(&b, len);
    tracing = 0;
    ERR_clear_error();
    if (r) { r->ntr = ntr; memcpy(r->tr, tr, sizeof(struct ev) * ntr); }
    *o = b;
    memset(bytes, 0, 256);
    if (b.data) memcpy(bytes, b.data, b.length < 256 ? b.length : 256);
    free(b.data);
    return ret;
}
static int bufmem(void)
{
    unsigned long n = 0; size_t L, M, len; int fl, nd;
    static unsigned char ba[256], bb[256], bc[256];
    for (fl = 0; fl < 2; fl++) for (nd = 0; nd < 2; nd++) for (M = 0; M <= 12; M++) for (L = 0; L <= M; L++) for (len = 0; len <= 40; len++) {
        BUF_MEM a, b, c; size_t ra, rb, rc2; struct res ta, tc; const char *w; int i;
        if (nd && (L || M)) continue;
        ra = runbuf(BUF_MEM_grow, L, M, (unsigned long)fl, nd, len, &a, ba, 1, &ta);
        rb = runbuf(V_BUF_MEM_grow, L, M, (unsigned long)fl, nd, len, &b, bb, 0, NULL);
        rc2 = runbuf(H_BUF_MEM_grow, L, M, (unsigned long)fl, nd, len, &c, bc, 1, &tc);
        n++;
        if (ra != rb || ra != rc2 || a.length != b.length || a.length != c.length || a.max != b.max || a.max != c.max || (a.data == NULL) != (b.data == NULL) || memcmp(ba, bb, 256) || memcmp(ba, bc, 256)) {
            printf("DIFF bufmem L=%zu M=%zu fl=%d nd=%d len=%zu: ret %zu %zu %zu length %zu %zu %zu max %zu %zu %zu\n", L, M, fl, nd, len, ra, rb, rc2, a.length, b.length, c.length, a.max, b.max, c.max);
            return 1;
        }
        /* with a custom allocator the calls themselves are upstream's, file and line included */
        ta.failed = tc.failed = 0; ta.ret = tc.ret = 0; ta.olen = tc.olen = 0; ta.n = tc.n = 0; ta.nerr = tc.nerr = 0; (void)w; (void)i;
        if (ta.ntr != tc.ntr) { printf("DIFF bufmem trace length L=%zu M=%zu fl=%d len=%zu: %d %d\n", L, M, fl, len, ta.ntr, tc.ntr); return 1; }
        for (i = 0; i < ta.ntr; i++)
            if (ta.tr[i].op != tc.tr[i].op || ta.tr[i].size != tc.tr[i].size || ta.tr[i].line != tc.tr[i].line || strcmp(ta.tr[i].file ? ta.tr[i].file : "", tc.tr[i].file ? tc.tr[i].file : "")) {
                printf("DIFF bufmem trace event %d L=%zu M=%zu fl=%d len=%zu: %c %zu %s:%d, %c %zu %s:%d\n", i, L, M, fl, len, ta.tr[i].op, ta.tr[i].size, ta.tr[i].file, ta.tr[i].line, tc.tr[i].op, tc.tr[i].size, tc.tr[i].file, tc.tr[i].line);
                return 1;
            }
    }
    /* the allocation of the growth fails: the same result, and the buffer stays as it was */
    buf_fail = 1;
    for (fl = 0; fl < 2; fl++) for (M = 0; M <= 12; M++) for (L = 0; L <= M; L++) {
        BUF_MEM a, b, c; size_t ra, rb, rc2;
        ra = runbuf(BUF_MEM_grow, L, M, (unsigned long)fl, 0, M + 5, &a, ba, 1, NULL);
        rb = runbuf(V_BUF_MEM_grow, L, M, (unsigned long)fl, 0, M + 5, &b, bb, 1, NULL);
        rc2 = runbuf(H_BUF_MEM_grow, L, M, (unsigned long)fl, 0, M + 5, &c, bc, 1, NULL);
        n++;
        if (ra != 0 || rb != 0 || rc2 != 0 || a.length != b.length || a.length != c.length || a.max != b.max || a.max != c.max || memcmp(ba, bb, 256) || memcmp(ba, bc, 256)) {
            printf("DIFF bufmem failure L=%zu M=%zu fl=%d: ret %zu %zu %zu\n", L, M, fl, ra, rb, rc2);
            return 1;
        }
    }
    buf_fail = 0;
    { /* above the limit: no allocation; only the real library reports */
        BUF_MEM a, b; size_t ra, rb;
        ra = runbuf(BUF_MEM_grow, 0, 0, 0, 1, 0x5ffffffdu, &a, ba, 0, NULL); ERR_clear_error();
        rb = runbuf(V_BUF_MEM_grow, 0, 0, 0, 1, 0x5ffffffdu, &b, bb, 0, NULL);
        if (ra != rb || a.length != b.length) { printf("DIFF bufmem limit\n"); return 1; }
    }
    { /* a WPACKET over a BUF_MEM, grown through the unit: the same bytes as through upstream */
        unsigned char src[300]; size_t i, k; int rep;
        for (i = 0; i < sizeof src; i++) src[i] = (unsigned char)(i * 7);
        for (rep = 0; rep < 2; rep++) {
            BUF_MEM *m = BUF_MEM_new(); WPACKET p; size_t wr;
            /* zeroed first: upstream's initialiser writes one bit of endfirst's word and the unit reads the whole word.  They
               never meet in the patched library, whose WPACKET copies are private; here the test mixes them on purpose */
            memset(&p, 0, sizeof p);
            if (!WPACKET_init(&p, m)) abort();
            for (k = 1; k < 300; k += 37)
                if (!(rep ? V_WPACKET_memcpy(&p, src, k) : WPACKET_memcpy(&p, src, k))) abort();
            WPACKET_get_total_written(&p, &wr);
            if (rep == 0) { memcpy(ba, m->data, 256); n += wr; } else if (memcmp(ba, m->data, 256)) { printf("DIFF WPACKET over BUF_MEM\n"); return 1; }
            WPACKET_cleanup(&p); BUF_MEM_free(m);
        }
    }
    printf("bufmem: %lu states: upstream, V and H give the same result, fields and bytes, and H upstream's calls with file and line\n", n);
    return 0;
}

int main(int c, char **v)
{
    if (!strcmp(v[1], "mem")) return mem();
    core_init();
    if (!strcmp(v[1], "bufmem")) return bufmem();
    if (!strcmp(v[1], "guard")) return guard(v[2]);
    if (!strcmp(v[1], "labels3")) return labels3();
    if (!strcmp(v[1], "bigshift")) return bigshift();
    if (!strcmp(v[1], "allocfail")) return allocfail();
    if (!strcmp(v[1], "alias")) return alias();
    if (!strcmp(v[1], "aliasa2u")) return aliasa2u();
    if (!strcmp(v[1], "crash")) return crash();
    if (!strcmp(v[1], "long")) return longf(v[2]);
    if (!strcmp(v[1], "label512")) return label512(v[2]);
    return 2;
}
