/* core.h: lockstep differential core.  The two builds, in one process:
 *   U  upstream crypto/punycode.c, real headers, real libcrypto (real CRYPTO_zalloc, WPACKET, ERR)
 *   V  the patched build: the units clightgen takes (crypto/punycode.c, patch/units/packet_ext.c, patch/shim/ossl_shim.c,
 *      quickproof/libc/libc.c) against patch/include, in one object, default allocator
 * and two views of them:
 *   H  V with custom allocators installed, so that file and line compare exactly with the real library
 *   P  this repository's crypto/punycode.c on the real headers and the real libcrypto: its edits alone
 * Compared per call: return value, whole output buffer (with guards), *pout_length, input bytes, allocator trace (op, size,
 * and file/line where the build gives them), error queue.  Expected: identical, except D1 at its trigger (never in the c2 lane,
 * LANE_C2) and that the real library reports a failed allocation (known difference; STRICT_ERR makes that a failure, as a positive
 * control).                                                                                                                       */
#ifndef CORE_H
#define CORE_H
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <openssl/crypto.h>
#include <openssl/err.h>

typedef int (*a2u_fn)(const char *, char *, size_t);
typedef int (*dec_fn)(const char *, const size_t, unsigned int *, unsigned int *);
int U_ossl_a2ulabel(const char *, char *, size_t);
int P_ossl_a2ulabel(const char *, char *, size_t);
int V_ossl_a2ulabel(const char *, char *, size_t);
int H_ossl_a2ulabel(const char *, char *, size_t);
int U_ossl_punycode_decode(const char *, const size_t, unsigned int *, unsigned int *);
int P_ossl_punycode_decode(const char *, const size_t, unsigned int *, unsigned int *);
int V_ossl_punycode_decode(const char *, const size_t, unsigned int *, unsigned int *);
int H_ossl_punycode_decode(const char *, const size_t, unsigned int *, unsigned int *);
int H_CRYPTO_set_mem_functions(void *(*)(size_t, const char *, int), void *(*)(void *, size_t, const char *, int),
                               void (*)(void *, const char *, int));

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define GUARD 0            /* ASan redzones do the job on exact-size blocks */
#endif
#endif
#ifndef GUARD
#define GUARD 64
#endif

#define MAXEV 32
#define MAXERR 8
struct ev { char op; size_t size; const char *file; int line; };
struct errent { unsigned long code; const char *file; int line; const char *func; };

static int tracing;
static unsigned long fail_at;  /* bit k: fail the allocation of index k of this call */
static long alloc_idx;
static int failed_one;
static int first_fail_ev;      /* index in the trace of the first failed allocation */
static struct ev tr[MAXEV];
static int ntr;

static void rec(char op, size_t n, const char *f, int l)
{
    if (tracing && ntr < MAXEV) { tr[ntr].op = op; tr[ntr].size = n; tr[ntr].file = f; tr[ntr].line = l; ntr++; }
}
static int should_fail(void)
{
    if (!tracing) return 0;
    {
        long k = alloc_idx++;
        if (k < 64 && ((fail_at >> k) & 1)) { if (!failed_one) first_fail_ev = ntr - 1; failed_one = 1; return 1; }
    }
    return 0;
}
/* real library hooks */
static void *h_malloc(size_t n, const char *f, int l)
{ rec('m', n, f, l); if (should_fail()) return NULL; return malloc(n); }
static void *h_realloc(void *p, size_t n, const char *f, int l)
{ rec('r', n, f, l); if (should_fail()) return NULL; return realloc(p, n); }
static void h_free(void *p, const char *f, int l)
{ if (p != NULL) rec('f', 0, f, l); else rec('F', 0, f, l); free(p); }
/* the verified configuration's malloc/free (objcopy --redefine-sym malloc=V_malloc free=V_free) */
void *V_malloc(size_t n)
{ rec('m', n, NULL, 0); if (should_fail()) return NULL; return malloc(n); }
void V_free(void *p)
{ if (p != NULL) rec('f', 0, NULL, 0); else rec('F', 0, NULL, 0); free(p); }

struct res {
    int ret;
    unsigned int olen;
    size_t n;                 /* bytes of buf */
    unsigned char *buf;
    int ntr;
    struct ev tr[MAXEV];
    int nerr;
    struct errent err[MAXERR];
    int failed;
    int ffe;
};
static void res_free(struct res *r) { free(r->buf); r->buf = NULL; }

static void grab_errs(struct res *r)
{
    const char *f, *fn, *d; int l, fl; unsigned long c;
    r->nerr = 0;
    while ((c = ERR_get_error_all(&f, &l, &fn, &d, &fl)) != 0)
        if (r->nerr < MAXERR) {
            r->err[r->nerr].code = c; r->err[r->nerr].file = f; r->err[r->nerr].line = l; r->err[r->nerr].func = fn;
            r->nerr++;
        }
}
static void die(const char *what, const unsigned char *s, size_t n, size_t outlen, unsigned long fa)
{
    size_t i;
    fprintf(stderr, "\nDIFF: %s\n  outlen=%zu fail_mask=%lx input(%zu)=", what, outlen, fa, n);
    for (i = 0; i < n && i < 200; i++) fprintf(stderr, "%02x", s[i]);
    fprintf(stderr, "\n");
    abort();
}

/* one a2ulabel call; pre = what the buffer holds before (outlen bytes), cap = real size of the buffer */
static void run_a2u(a2u_fn f, const char *s, size_t n, int null_out, size_t outlen, size_t cap,
                    const unsigned char *pre, unsigned long fa, struct res *r)
{
    char *in = malloc(n + 1);
    unsigned char *blk = NULL, *out = NULL;
    size_t i;

    memcpy(in, s, n); in[n] = 0;
    if (!null_out) {
        blk = malloc(cap + 2 * GUARD + (cap == 0 && GUARD == 0 ? 1 : 0));
        memset(blk, 0xC3, cap + 2 * GUARD);
        out = blk + GUARD;
        if (pre != NULL) memcpy(out, pre, cap);
    }
    ntr = 0; alloc_idx = 0; fail_at = fa; failed_one = 0; first_fail_ev = -1; tracing = 1;
    r->ret = f(in, (char *)out, outlen);
    tracing = 0;
    r->ntr = ntr; memcpy(r->tr, tr, sizeof(struct ev) * ntr); r->failed = failed_one; r->ffe = first_fail_ev;
    grab_errs(r);
    r->olen = 0;
    if (memcmp(in, s, n) != 0 || in[n] != 0) die("input changed", (const unsigned char *)s, n, outlen, fa);
    r->n = null_out ? 0 : cap;
    r->buf = malloc(cap + 1);
    if (!null_out) {
        memcpy(r->buf, out, cap);
        for (i = 0; i < GUARD; i++)
            if (blk[i] != 0xC3 || out[cap + i] != 0xC3) die("guard overwritten", (const unsigned char *)s, n, outlen, fa);
    }
    free(blk);
    free(in);
}

/* one decode call: the input has no NUL after it; cap = cells allocated; maxout = *pout_length on entry */
static void run_dec(dec_fn f, const char *s, size_t n, int null_out, unsigned int maxout, size_t cap,
                    const unsigned int *pre, struct res *r)
{
    char *in = malloc(n ? n : 1);
    unsigned char *blk = NULL;
    unsigned int *out = NULL, olen = maxout;
    size_t i;

    memcpy(in, s, n);
    if (!null_out) {
        blk = malloc(cap * sizeof(unsigned int) + 2 * GUARD + (cap == 0 && GUARD == 0 ? 1 : 0));
        memset(blk, 0xC3, cap * sizeof(unsigned int) + 2 * GUARD);
        out = (unsigned int *)(blk + GUARD);
        if (pre != NULL) memcpy(out, pre, cap * sizeof(unsigned int));
    }
    ntr = 0; alloc_idx = 0; fail_at = 0; failed_one = 0; first_fail_ev = -1; tracing = 1;
    r->ret = f(in, n, out, &olen);
    tracing = 0;
    r->ntr = ntr; memcpy(r->tr, tr, sizeof(struct ev) * ntr); r->failed = 0;
    grab_errs(r);
    r->olen = olen;
    if (memcmp(in, s, n) != 0) die("decode input changed", (const unsigned char *)s, n, maxout, 0);
    r->n = null_out ? 0 : cap * sizeof(unsigned int);
    r->buf = malloc(r->n + 1);
    if (!null_out) {
        memcpy(r->buf, out, r->n);
        for (i = 0; i < GUARD; i++)
            if (blk[i] != 0xC3 || ((unsigned char *)(out + cap))[i] != 0xC3)
                die("decode guard overwritten", (const unsigned char *)s, n, maxout, 0);
    }
    free(blk);
    free(in);
}

/* install the custom allocators in the real library and in H, and check that V did not get them with H: V's allocator takes the
   default path, whose calls carry no file.  (ASan's COMDATs can make two builds of one object share their state.) */
static void core_init(void)
{
    struct res r;

    if (!CRYPTO_set_mem_functions(h_malloc, h_realloc, h_free)) abort();
    if (!H_CRYPTO_set_mem_functions(h_malloc, h_realloc, h_free)) { fprintf(stderr, "H is not on the custom allocator\n"); abort(); }
    OPENSSL_init_crypto(0, NULL);
    ERR_clear_error();
    /* touch the thread's error state, so that its one-off allocation does not land in a trace */
    ERR_raise(ERR_LIB_CRYPTO, ERR_R_INTERNAL_ERROR);
    ERR_clear_error();
    run_a2u(V_ossl_a2ulabel, "a", 1, 0, 8, 8, NULL, 0, &r);
    if (r.ntr < 1 || r.tr[0].file != NULL) { fprintf(stderr, "V is on a custom allocator\n"); abort(); }
    res_free(&r);
    run_a2u(H_ossl_a2ulabel, "a", 1, 0, 8, 8, NULL, 0, &r);
    if (r.ntr < 1 || r.tr[0].file == NULL) { fprintf(stderr, "H is not on the custom allocator\n"); abort(); }
    res_free(&r);
}

/* same_core: ret, olen, whole buffer.  mode bit 1: full trace with file and line; bit 2: trace op and size;
   bit 4: error queues equal */
#define C_TRACE_FULL 1
#define C_TRACE_OPS 2
#define C_ERR 4
#define C_TRACE_TO_FAIL 8   /* a is the real library: compare its trace up to its first failed allocation only */
static const char *same(const struct res *a, const struct res *b, int mode)
{
    int i;
    if (a->ret != b->ret) return "return value";
    if (a->olen != b->olen) return "*pout_length";
    if (a->n != b->n) return "buffer size";
    if (a->n && memcmp(a->buf, b->buf, a->n) != 0) return "buffer contents";
    if (mode & (C_TRACE_FULL | C_TRACE_OPS)) {
        int m = a->ntr, j = 0, k = 0;
        if ((mode & C_TRACE_TO_FAIL) && a->failed) m = a->ffe + 1;
        if (!(mode & C_TRACE_TO_FAIL) && a->failed != b->failed) return "one failed an allocation, the other not";
        if (mode & C_TRACE_TO_FAIL) {
            if (m != b->ntr) return "allocator trace length";
        }
        /* events up to the first failed allocation compare one for one.  After it (only the real library's failure
           report runs there) the frees depend on what the error ring's slot held, so free(p) and free(NULL) are the
           same event; the allocations must still be identical */
        for (i = 0; i < m; i++) {
            const struct ev *x = &a->tr[i], *y = &b->tr[i];
            int after = a->failed && i > a->ffe;
            if (i >= b->ntr) return "allocator trace length";
            if (after ? ((x->op == 'f' || x->op == 'F') != (y->op == 'f' || y->op == 'F')) || (x->op == 'm' && y->op != 'm')
                      : x->op != y->op)
                return "allocator trace op";
            if (x->size != y->size) return "allocator trace size";
            if ((mode & C_TRACE_FULL)
                && (x->line != y->line || strcmp(x->file ? x->file : "", y->file ? y->file : "")))
                return "allocator trace file/line";
        }
        if (!(mode & C_TRACE_TO_FAIL) && a->ntr != b->ntr) return "allocator trace length";
        (void)j; (void)k;
    }
    if (mode & C_ERR) {
        if (a->nerr != b->nerr) return "error queue length";
        for (i = 0; i < a->nerr; i++)
            if (a->err[i].code != b->err[i].code || a->err[i].line != b->err[i].line
                || strcmp(a->err[i].file ? a->err[i].file : "", b->err[i].file ? b->err[i].file : "")
                || strcmp(a->err[i].func ? a->err[i].func : "", b->err[i].func ? b->err[i].func : ""))
                return "error queue entry";
    }
    return NULL;
}

/* has a label with the ACE prefix not in lowercase: the trigger of D1 */
static int upper_ace(const char *s, size_t n)
{
    size_t j;
    for (j = 0; j + 3 < n; j++)
        if ((j == 0 || s[j - 1] == '.') && (s[j] == 'x' || s[j] == 'X') && (s[j + 1] == 'n' || s[j + 1] == 'N')
            && s[j + 2] == '-' && s[j + 3] == '-' && (s[j] != 'x' || s[j + 1] != 'n'))
            return 1;
    return 0;
}

/* d: what the patched build must act as upstream on.  With D1, the string with the ACE prefix of every label in lowercase; returns 1
   when that changed anything.  In the c2 lane the string itself: nothing may differ. */
static int norm(char *d, const char *s, size_t n)
{
    size_t j;
    int ch = 0;

    memcpy(d, s, n);
    d[n] = 0;
#ifndef LANE_C2
    for (j = 0; j + 3 < n; j++)
        if ((j == 0 || s[j - 1] == '.') && (s[j] == 'x' || s[j] == 'X') && (s[j + 1] == 'n' || s[j + 1] == 'N')
            && s[j + 2] == '-' && s[j + 3] == '-') {
            if (s[j] != 'x' || s[j + 1] != 'n') ch = 1;
            d[j] = 'x'; d[j + 1] = 'n';
        }
#else
    (void)j;
#endif
    return ch;
}

/* the expected V-vs-U difference: on a failed allocation the real library pushes ERR_R_MALLOC_FAILURE and the shim
   pushes nothing.  STRICT_ERR makes that a failure (a positive control for the harness). */
static const char *check_failure_report(const struct res *real, const struct res *shim)
{
#ifdef STRICT_ERR
    return same(real, shim, C_ERR);
#else
    if (shim->nerr != 0) return "shim pushed an error";
    if (!real->failed) return real->nerr == 0 ? NULL : "real pushed an error without a failed allocation";
    if (real->nerr != 1 || ERR_GET_LIB(real->err[0].code) != ERR_LIB_CRYPTO
        || ERR_GET_REASON(real->err[0].code) != ERR_R_MALLOC_FAILURE)
        return "real failure report is not one ERR_R_MALLOC_FAILURE";
    return NULL;
#endif
}

static unsigned long st_a2u, st_dec, st_flag, st_changed, st_fail, st_nullout, st_ok[3], st_dec_ok[2];

/* the whole check of one a2ulabel call: off D1's trigger every build must act as upstream on the string, and on it as upstream on the
   string with lowercase prefixes */
static void check_a2u(const char *s, size_t n, int null_out, size_t outlen, size_t cap, const unsigned char *pre, unsigned long fa,
                      unsigned char *post)
{
    static char *nb; static size_t nbcap;
    struct res u, un, p, v, h;
    const struct res *e;
    const char *w;
    int flag;
    size_t i = strlen(s) < n ? strlen(s) : n;

    n = i;   /* what ossl_a2ulabel sees */
    if (nbcap < n + 1) { nb = realloc(nb, n + 1); nbcap = n + 1; }
    flag = norm(nb, s, n);
    run_a2u(U_ossl_a2ulabel, s, n, null_out, outlen, cap, pre, fa, &u);
    if (flag) run_a2u(U_ossl_a2ulabel, nb, n, null_out, outlen, cap, pre, fa, &un);
    e = flag ? &un : &u;
    run_a2u(P_ossl_a2ulabel, s, n, null_out, outlen, cap, pre, fa, &p);
    run_a2u(V_ossl_a2ulabel, s, n, null_out, outlen, cap, pre, fa, &v);
    run_a2u(H_ossl_a2ulabel, s, n, null_out, outlen, cap, pre, fa, &h);
    if ((w = same(e, &p, C_TRACE_FULL | C_ERR)) != NULL) die(w, (unsigned char *)s, n, outlen, fa);
    if ((w = same(e, &v, C_TRACE_OPS | C_TRACE_TO_FAIL)) != NULL) die(w, (unsigned char *)s, n, outlen, fa);
    if ((w = same(e, &h, C_TRACE_FULL | C_TRACE_TO_FAIL)) != NULL) die(w, (unsigned char *)s, n, outlen, fa);
    if ((w = check_failure_report(e, &v)) != NULL) die(w, (unsigned char *)s, n, outlen, fa);
    if ((w = check_failure_report(e, &h)) != NULL) die(w, (unsigned char *)s, n, outlen, fa);
    st_a2u++; st_flag += upper_ace(s, n); st_fail += e->failed; st_nullout += null_out; st_ok[e->ret + 1]++;
    if (flag && same(&u, &p, C_TRACE_FULL | C_ERR) != NULL) st_changed++;
    if (post != NULL && !null_out) memcpy(post, e->buf, cap);
    res_free(&u); res_free(&p); res_free(&v); res_free(&h);
    if (flag) res_free(&un);
}

static void check_dec(const char *s, size_t n, int null_out, unsigned int maxout, size_t cap, const unsigned int *pre,
                      unsigned int *post)
{
    struct res u, p, v, h;
    const char *w;

    run_dec(U_ossl_punycode_decode, s, n, null_out, maxout, cap, pre, &u);
    run_dec(P_ossl_punycode_decode, s, n, null_out, maxout, cap, pre, &p);
    run_dec(V_ossl_punycode_decode, s, n, null_out, maxout, cap, pre, &v);
    run_dec(H_ossl_punycode_decode, s, n, null_out, maxout, cap, pre, &h);
    if ((w = same(&u, &p, C_TRACE_FULL | C_ERR)) != NULL) die(w, (unsigned char *)s, n, maxout, 0);
    if ((w = same(&u, &v, C_TRACE_OPS | C_ERR)) != NULL) die(w, (unsigned char *)s, n, maxout, 0);
    if ((w = same(&u, &h, C_TRACE_FULL | C_ERR)) != NULL) die(w, (unsigned char *)s, n, maxout, 0);
    if (u.ntr != 0) die("decode touched the allocator", (unsigned char *)s, n, maxout, 0);
    st_dec++; st_dec_ok[u.ret == 1]++;
    if (post != NULL && !null_out) memcpy(post, u.buf, u.n);
    res_free(&u); res_free(&p); res_free(&v); res_free(&h);
}
#endif
