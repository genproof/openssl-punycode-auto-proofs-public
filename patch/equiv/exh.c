/* exh.c MODE [part nparts]: exhaustive lockstep runs (gcc -O3, no sanitizers): U, P, V, H on every call, whole buffers with guards. */
#include "core.h"
#include <stdio.h>
#define B 96
#define G 32
typedef unsigned char u8;
static u8 ob[5][B + 2 * G];
static const a2u_fn IM[4] = { U_ossl_a2ulabel, P_ossl_a2ulabel, V_ossl_a2ulabel, H_ossl_a2ulabel };
static const dec_fn DM[4] = { U_ossl_punycode_decode, P_ossl_punycode_decode, V_ossl_punycode_decode, H_ossl_punycode_decode };
static unsigned long calls, flagged, changed, rc[3];

static void fail(const char *w, const char *s, size_t n, size_t o)
{
    size_t i;
    fprintf(stderr, "DIFF %s outlen=%zu input=", w, o);
    for (i = 0; i < n; i++) fprintf(stderr, "%02x", (u8)s[i]);
    fprintf(stderr, "\n");
    abort();
}
/* one string, one outlen (or NULL out): U, P, V, H, whole buffers; on D1's trigger P, V, H against U on the lowercase prefixes */
static inline void one(const char *s, size_t n, size_t outlen, int nullout)
{
    char nb[16];
    int r[5], k, e, flag = 0;
    if (n >= 4) flag = norm(nb, s, n);
    for (k = 0; k < 4; k++) {
        memset(ob[k], 0xC3, sizeof ob[k]);
        r[k] = IM[k](s, nullout ? NULL : (char *)ob[k] + G, outlen);
    }
    if (flag) {
        memset(ob[4], 0xC3, sizeof ob[4]);
        r[4] = U_ossl_a2ulabel(nb, nullout ? NULL : (char *)ob[4] + G, outlen);
    }
    e = flag ? 4 : 0;
    calls++;
    for (k = 1; k < 4; k++)
        if (r[k] != r[e] || memcmp(ob[k], ob[e], sizeof ob[0])) fail(k == 1 ? "P!=U" : k == 2 ? "V!=U" : "H!=U", s, n, outlen);
    flagged += upper_ace(s, n);
    if (flag && (r[0] != r[1] || memcmp(ob[0], ob[1], sizeof ob[0]))) changed++;
    rc[r[e] + 1]++;
}
static const size_t OL[] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 32, 96 };
#define NOL (sizeof(OL) / sizeof(OL[0]))
static void alloutlen(const char *s, size_t n)
{
    size_t i;
    for (i = 0; i < NOL; i++) one(s, n, OL[i], 0);
    one(s, n, 8, 1); one(s, n, 0, 1);
}

static void dec1(const char *s, size_t n, unsigned cap)
{
    static unsigned a[4][16 + 8]; unsigned ol[4]; int r[4], k; unsigned i;
    for (k = 0; k < 4; k++) {
        for (i = 0; i < 24; i++) a[k][i] = 0xA5A50000u + i;
        ol[k] = cap;
        r[k] = DM[k](s, n, a[k] + 4, &ol[k]);
    }
    calls++;
    for (k = 1; k < 4; k++)
        if (r[k] != r[0] || ol[k] != ol[0] || memcmp(a[k], a[0], sizeof a[0])) fail("decode", s, n, cap);
    rc[r[0] + 1]++;
}

int main(int argc, char **argv)
{
    const char *m = argv[1];
    int part = argc > 2 ? atoi(argv[2]) : 0, np = argc > 3 ? atoi(argv[3]) : 1;
    char s[32];
    unsigned a, b, c, d, cap;
    core_init();
    if (!strcmp(m, "a2u3")) {            /* every string up to 3 octets, every outlen boundary, NULL */
        if (part == 0) { s[0] = 0; alloutlen(s, 0); }
        for (a = 1; a < 256; a++) { if ((int)(a % np) != part) continue;
            s[0] = a; s[1] = 0; alloutlen(s, 1);
            for (b = 1; b < 256; b++) { s[1] = b; s[2] = 0; alloutlen(s, 2);
                for (c = 1; c < 256; c++) { s[2] = c; s[3] = 0; alloutlen(s, 3); } } }
    } else if (!strcmp(m, "a2upre")) {   /* the 4 case forms + "xn--", then every suffix up to 3 octets */
        static const char *P[] = { "xn--", "XN--", "Xn--", "xN--" };
        int p;
        for (p = 0; p < 4; p++) {
            memcpy(s, P[p], 4);
            if (part == 0) { s[4] = 0; alloutlen(s, 4); }
            for (a = 1; a < 256; a++) { if ((int)(a % np) != part) continue;
                s[4] = a; s[5] = 0; alloutlen(s, 5);
                for (b = 1; b < 256; b++) { s[5] = b; s[6] = 0; alloutlen(s, 6);
                    for (c = 1; c < 256; c++) { s[6] = c; s[7] = 0; alloutlen(s, 7); } } }
        }
    } else if (!strcmp(m, "a2u4")) {     /* every 4-octet string: which of them does the patch change? */
        for (a = 1; a < 256; a++) { if ((int)(a % np) != part) continue;
            s[0] = a; for (b = 1; b < 256; b++) { s[1] = b; for (c = 1; c < 256; c++) { s[2] = c;
                for (d = 1; d < 256; d++) { s[3] = d; s[4] = 0; one(s, 4, 96, 0); } } } }
    } else if (!strcmp(m, "a2udot")) {   /* labels at every position: 9 symbols, length up to 9 */
        static const char AL[] = { '.', 'x', 'X', 'n', 'N', '-', 'a', (char)0x80, (char)0xFF };
        unsigned long tot = 1; int L, i;
        for (L = 0; L <= 9; L++, tot *= 9) {
            unsigned long v;
            for (v = 0; v < tot; v++) {
                unsigned long t = v;
                if ((int)(v % np) != part) continue;
                for (i = 0; i < L; i++) { s[i] = AL[t % 9]; t /= 9; }
                s[L] = 0;
                one(s, L, 96, 0); one(s, L, L, 0); one(s, L, L + 1, 0); one(s, L, L ? L - 1 : 0, 0); one(s, L, 3, 0);
            }
        }
    } else if (!strcmp(m, "dec4")) {     /* every byte string up to 4 octets (NUL included), bounds 0..5 */
        static const unsigned CP[] = { 0, 1, 2, 3, 4, 5 };
        size_t ci;
        for (ci = 0; ci < 6; ci++) { cap = CP[ci];
            if (part == 0) dec1(s, 0, cap);
            for (a = 0; a < 256; a++) { if ((int)(a % np) != part) continue; s[0] = a; dec1(s, 1, cap);
                for (b = 0; b < 256; b++) { s[1] = b; dec1(s, 2, cap);
                    for (c = 0; c < 256; c++) { s[2] = c; dec1(s, 3, cap);
                        for (d = 0; d < 256; d++) { s[3] = d; dec1(s, 4, cap); } } } } }
    } else if (!strcmp(m, "decalpha")) { /* 12 symbols that exercise each digit class, length up to 8, bounds 0..9 */
        static const char AL[] = { '-', 'a', 'b', 'z', 'A', 'Z', '0', '9', (char)0x80, (char)0xFF, '.', 0 };
        unsigned long tot = 1, v; int L, i;
        for (L = 0; L <= 8; L++, tot *= 12)
            for (v = 0; v < tot; v++) {
                unsigned long t = v;
                if ((int)(v % np) != part) continue;
                for (i = 0; i < L; i++) { s[i] = AL[t % 12]; t /= 12; }
                for (cap = 0; cap <= 9; cap++) dec1(s, L, cap);
            }
    } else if (!strcmp(m, "fail")) {     /* full comparator incl. error queue, every outlen and NULL, failure masks */
        static const char *P[] = { "", "xn--", "XN--", "Xn--", "xN--" };
        static const unsigned long M[] = { 0, 1, 3, 7, ~0ul };
        int p; size_t i, k;
        for (p = 0; p < 5; p++) {
            size_t pl = strlen(P[p]);
            memcpy(s, P[p], pl);
            for (a = 0; a < 256; a++) { if ((int)(a % np) != part) continue;
                for (b = (a == 0 ? 255 : 0); b < 256; b++) {
                    size_t n = pl; if (a) s[n++] = a; if (a && b) s[n++] = b; s[n] = 0;
                    if (a && !b) { /* one suffix octet */ }
                    for (i = 0; i < NOL; i++) for (k = 0; k < 5; k++) {
                        static unsigned char pre[128];
                        memset(pre, 0x5A, sizeof pre);
                        check_a2u(s, n, 0, OL[i], OL[i], pre, M[k], NULL);
                    }
                    for (k = 0; k < 5; k++) check_a2u(s, n, 1, 8, 8, NULL, M[k], NULL);
                }
            }
        }
        calls = st_a2u; flagged = st_flag; changed = st_changed;
    } else { fprintf(stderr, "mode?\n"); return 2; }
    printf("%s part %d/%d: calls %lu, %lu with a prefix not in lowercase, %lu changed by D1, results -1/0/1: %lu/%lu/%lu\n", m, part, np, calls, flagged, changed, rc[0], rc[1], rc[2]);
    if (!strcmp(m, "fail")) printf("  allocation failures injected %lu, null out %lu\n", st_fail, st_nullout);
    return 0;
}
