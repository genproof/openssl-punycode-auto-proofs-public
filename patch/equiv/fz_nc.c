/* libFuzzer target: the caller of ossl_a2ulabel.  crypto/x509/v3_ncons.c twice in one process: U_NAME_CONSTRAINTS_check calls
 * upstream's ossl_a2ulabel, V_NAME_CONSTRAINTS_check the patched build's.  Off D1's trigger they must agree on every input; on it, V
 * on a constraint must agree with U on the constraint with lowercase prefixes.  In the c2 lane they must always agree. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/x509.h>
#include <openssl/x509v3.h>
#include <openssl/err.h>
#include <openssl/objects.h>
#include "crypto/x509.h"

int U_NAME_CONSTRAINTS_check(X509 *x, NAME_CONSTRAINTS *nc);
int V_NAME_CONSTRAINTS_check(X509 *x, NAME_CONSTRAINTS *nc);
int U_ossl_a2ulabel(const char *, char *, size_t);
void *V_malloc(size_t n) { return malloc(n); }
void V_free(void *p) { free(p); }

static int norm(char *d, const char *s, size_t n)
{
    size_t j; int ch = 0;
    memcpy(d, s, n); d[n] = 0;
    for (j = 0; j + 3 < n; j++)
        if ((j == 0 || s[j - 1] == '.') && (s[j] == 'x' || s[j] == 'X') && (s[j + 1] == 'n' || s[j + 1] == 'N')
            && s[j + 2] == '-' && s[j + 3] == '-') {
            if (s[j] != 'x' || s[j + 1] != 'n') ch = 1;
            d[j] = 'x'; d[j + 1] = 'n';
        }
    return ch;
}

static GENERAL_SUBTREE *subtree(const char *b, size_t n)
{
    GENERAL_SUBTREE *st = GENERAL_SUBTREE_new();
    ASN1_IA5STRING *s = ASN1_IA5STRING_new();
    ASN1_STRING_set(s, b, (int)n);
    GENERAL_NAME_set0_value(st->base, GEN_EMAIL, s);
    return st;
}

static NAME_CONSTRAINTS *mknc(const char *b1, size_t n1, int perm1, const char *b2, size_t n2, int perm2, int have2)
{
    NAME_CONSTRAINTS *nc = NAME_CONSTRAINTS_new();
    if (perm1) { nc->permittedSubtrees = sk_GENERAL_SUBTREE_new_null(); sk_GENERAL_SUBTREE_push(nc->permittedSubtrees, subtree(b1, n1)); }
    else { nc->excludedSubtrees = sk_GENERAL_SUBTREE_new_null(); sk_GENERAL_SUBTREE_push(nc->excludedSubtrees, subtree(b1, n1)); }
    if (have2) {
        STACK_OF(GENERAL_SUBTREE) **k = perm2 ? &nc->permittedSubtrees : &nc->excludedSubtrees;
        if (*k == NULL) *k = sk_GENERAL_SUBTREE_new_null();
        sk_GENERAL_SUBTREE_push(*k, subtree(b2, n2));
    }
    return nc;
}

static X509 *mkcert(const unsigned char *m, size_t n)
{
    X509 *x = X509_new();
    GENERAL_NAME *g = GENERAL_NAME_new();
    ASN1_TYPE *v = ASN1_TYPE_new();
    ASN1_UTF8STRING *u = ASN1_UTF8STRING_new();
    ASN1_STRING_set(u, m, (int)n);
    ASN1_TYPE_set(v, V_ASN1_UTF8STRING, u);
    GENERAL_NAME_set0_othername(g, OBJ_nid2obj(NID_id_on_SmtpUTF8Mailbox), v);
    x->altname = sk_GENERAL_NAME_new_null();
    sk_GENERAL_NAME_push(x->altname, g);
    return x;
}

static unsigned long tot, flagged, changed, ok_res, viol, unspec;
#ifdef PRINT_STATS
static void stats(void)
{
    fprintf(stderr, "calls %lu, %lu with a prefix not in lowercase, %lu changed by D1; results OK %lu, violation %lu, other %lu\n", tot, flagged, changed, ok_res, viol, unspec);
}
#endif
int LLVMFuzzerInitialize(int *c, char ***v)
{
    (void)c; (void)v;
#ifdef PRINT_STATS
    atexit(stats);
#endif
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *d, size_t sz)
{
    char b1[600], b2[600], n1[600], n2[600], mb[1400], ul[512];
    size_t l1, l2, lm, pos;
    unsigned f;
    int fl, ru, rn, rv;
    NAME_CONSTRAINTS *nc, *ncn;
    X509 *x;

    if (sz < 4) return 0;
    f = d[0]; l1 = d[1]; l2 = d[2]; lm = d[3]; pos = 4;
    if (f & 0x80) l1 *= 2;
    if (l1 > sz - pos) l1 = sz - pos;
    memcpy(b1, d + pos, l1); b1[l1] = 0; pos += l1;
    if (l2 > sz - pos) l2 = sz - pos;
    memcpy(b2, d + pos, l2); b2[l2] = 0; pos += l2;
    if (lm > sz - pos) lm = sz - pos;
    memcpy(mb, d + pos, lm); mb[lm] = 0;
    switch ((f >> 3) & 3) {   /* mailboxes that are near the constraint */
    case 1: { /* the U-label form of the constraint's host */
        char t[600]; norm(t, b1, strlen(b1));
        if (U_ossl_a2ulabel(t, ul, sizeof(ul)) == 1) {
            lm = (size_t)snprintf(mb, sizeof(mb), "u@%s", ul);
        }
        break; }
    case 2: /* the constraint's host, literally */
        lm = (size_t)snprintf(mb, sizeof(mb), "u@%s", b1);
        break;
    default: break;
    }
    fl = norm(n1, b1, l1);
    if (f & 4) fl |= norm(n2, b2, l2); else memcpy(n2, b2, l2 + 1);
    x = mkcert((unsigned char *)mb, lm);
    nc = mknc(b1, l1, f & 1, b2, l2, f & 2, f & 4);
    ncn = mknc(n1, l1, f & 1, n2, l2, f & 2, f & 4);
    ERR_clear_error();
    ru = U_NAME_CONSTRAINTS_check(x, nc);
    rn = U_NAME_CONSTRAINTS_check(x, ncn);
    rv = V_NAME_CONSTRAINTS_check(x, nc);
    ERR_clear_error();
    tot++; flagged += fl;
#ifdef LANE_C2
    rn = ru;
#else
    if (!fl) rn = ru;
#endif
    if (fl && ru != rv) changed++;
    if (rn == X509_V_OK) ok_res++; else if (rn == X509_V_ERR_PERMITTED_VIOLATION || rn == X509_V_ERR_EXCLUDED_VIOLATION) viol++; else unspec++;
    if (rn != rv) {
        fprintf(stderr, "DIFF nc: flag=%d ru=%d rn=%d rv=%d base=%s mailbox=%s\n", fl, ru, rn, rv, b1, mb);
        abort();
    }
    X509_free(x);
    NAME_CONSTRAINTS_free(nc);
    NAME_CONSTRAINTS_free(ncn);
    return 0;
}
