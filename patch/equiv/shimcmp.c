/* shimcmp.c: the unit's strlen, strchr, strncmp (patch/include/internal/common.h) against glibc's, and OPENSSL_strncasecmp against
 * crypto/o_str.c with crypto/ctype.c, exhaustively over byte values, chars above 127 included.  Built twice: default (signed char) and
 * -funsigned-char. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include "internal/common.h"
#undef strlen
#undef strchr
#undef strncmp
#undef OPENSSL_strncasecmp
int r_strncasecmp(const char *, const char *, size_t);
static int sg(int x) { return (x > 0) - (x < 0); }
static unsigned long n_len, n_chr, n_cmp, n_case, n_pre;
int main(void)
{
    static char a[8], b[8];
    unsigned i, j, k, l; int c; size_t n;
    static const size_t NS[] = { 0, 1, 2, 3, 4, 5, (size_t)-1 };
    static const unsigned T[] = { 0, 1, 'A', 'Z', '[', 'a', 'z', '{', '@', '`', 0x7F, 0x80, 0xC1, 0xD8, 0xDA, 0xE1, 0xFF };
#define NT (sizeof T / sizeof T[0])
    for (i = 0; i < 256; i++) for (j = 0; j < 256; j++) for (k = 0; k < 4; k++) {
        a[0] = i; a[1] = j; a[2] = k ? T[k * 4] : 0; a[3] = 0;
        if (strlen(a) != qp_strlen(a)) { printf("strlen DIFF\n"); return 1; } n_len++;
        for (c = -1024; c <= 1024; c++) { if (strchr(a, c) != qp_strchr(a, c)) { printf("strchr DIFF c=%d\n", c); return 1; } n_chr++; }
        if (strchr(a, INT_MIN) != qp_strchr(a, INT_MIN) || strchr(a, INT_MAX) != qp_strchr(a, INT_MAX)) { printf("strchr DIFF lim\n"); return 1; }
    }
    /* all pairs of first bytes, all second bytes on one side against a table on the other: every sign and fold */
    for (i = 0; i < 256; i++) for (j = 0; j < 256; j++) for (k = 0; k < NT; k++) for (l = 0; l < NT; l++) for (n = 0; n < 7; n++) {
        a[0] = i; a[1] = T[k]; a[2] = 'q'; a[3] = 0;
        b[0] = j; b[1] = T[l]; b[2] = 'q'; b[3] = 0;
        if (sg(strncmp(a, b, NS[n])) != sg(qp_strncmp(a, b, NS[n]))) { printf("strncmp DIFF %x %x %x %x n=%zu\n", i, j, T[k], T[l], NS[n]); return 1; }
        n_cmp++;
        if (r_strncasecmp(a, b, NS[n]) != qp_strncasecmp(a, b, NS[n])) { printf("strncasecmp DIFF %x %x %x %x n=%zu\n", i, j, T[k], T[l], NS[n]); return 1; }
        n_case++;
    }
    /* every 4-octet string: the prefix tests, and exactly which strings pass the one D1 uses */
    { unsigned long lc = 0, m = 0; unsigned d;
      for (i = 0; i < 256; i++) for (j = 0; j < 256; j++) for (k = 0; k < 256; k++) for (d = 0; d < 256; d++) {
        int ll, gg, rr, ss;
        a[0] = i; a[1] = j; a[2] = k; a[3] = d; a[4] = 0;
        ll = qp_strncmp(a, "xn--", 4) == 0; gg = strncmp(a, "xn--", 4) == 0;
        rr = r_strncasecmp(a, "xn--", 4) == 0; ss = qp_strncasecmp(a, "xn--", 4) == 0;
        n_pre++;
        if (ll != gg || rr != ss) { printf("prefix DIFF %x %x %x %x\n", i, j, k, d); return 1; }
        lc += ll;
        if (rr) { m++; printf("  folds to xn--: %02x %02x %02x %02x\n", i, j, k, d); }
      }
      printf("prefix: %lu of 2^32 strings match case-insensitively, %lu case-sensitively\n", m, lc);
    }
    printf("char is %s; strlen %lu, strchr %lu, strncmp %lu, strncasecmp %lu, prefix %lu comparisons: no difference\n", (char)0x80 < 0 ? "signed" : "unsigned", n_len, n_chr, n_cmp, n_case, n_pre);
    return 0;
}
