/*
 * openssl-punycode: header shim for OpenSSL's include/internal/common.h (NOT upstream's file).
 *
 * crypto/punycode.c and the WPACKET functions need ossl_likely, ossl_assert and HAS_PREFIX, and the fix D1 in
 * crypto/punycode.c HAS_CASE_PREFIX.  Their definitions below are copied verbatim from
 * include/internal/common.h of openssl-3.6.5 (patch/extract.py --check compares them), in the
 * configuration of a release build: NDEBUG is defined (OpenSSL's Configure adds -DNDEBUG unless --debug), so
 * ossl_assert(x) is ossl_likely((x) != 0), a test that never aborts.  The headers upstream's file includes for
 * these files' needs: <stdlib.h>, <string.h> (strchr, strlen, strncmp, memcpy, memset), <limits.h>
 * (UINT_MAX; upstream gets it through internal/e_os.h), and openssl/e_os2.h (ossl_inline).  The program has no C library
 * but malloc and free and quickproof/libc/libc.c, so strlen, strchr, strncmp and OPENSSL_strncasecmp are here in plain C,
 * static: private to the unit that calls them, they define nothing for the rest of the program.
 */
#ifndef OSSL_SHIM_INTERNAL_COMMON_H
#define OSSL_SHIM_INTERNAL_COMMON_H

#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <openssl/e_os2.h>

#ifndef NDEBUG
#error "the verified configuration is a release build (-DNDEBUG): ossl_assert never aborts"
#endif

#if defined(__GNUC__) || defined(__clang__)
#define ossl_likely(x) __builtin_expect(!!(x), 1)
#define ossl_unlikely(x) __builtin_expect(!!(x), 0)
#else
#define ossl_likely(x) (x)
#define ossl_unlikely(x) (x)
#endif

#ifdef NDEBUG
#define ossl_assert(x) ossl_likely((x) != 0)
#endif

static ossl_inline size_t qp_strlen(const char *s)
{
    size_t n = 0;

    while (s[n] != '\0')
        n++;
    return n;
}

static ossl_inline char *qp_strchr(const char *s, int c)
{
    size_t i = 0;
    char ch = (char)c;

    for (;;) {
        if (s[i] == ch)
            return (char *)(s + i);
        if (s[i] == '\0')
            return NULL;
        i++;
    }
}

static ossl_inline int qp_strncmp(const char *s1, const char *s2, size_t n)
{
    size_t i;
    unsigned char c1, c2;

    for (i = 0; i != n; i++) {
        c1 = (unsigned char)s1[i];
        c2 = (unsigned char)s2[i];
        if (c1 != c2)
            return c1 < c2 ? -1 : 1;
        if (c1 == 0)
            return 0;
    }
    return 0;
}

/* crypto/ctype.c ossl_tolower on an ASCII platform (ossl_toascii is the identity there). */
static ossl_inline int qp_tolower(int c)
{
    return (c >= 'A' && c <= 'Z') ? c ^ 0x20 : c;
}

/* crypto/o_str.c, with the assignment taken out of the condition. */
static ossl_inline int qp_strncasecmp(const char *s1, const char *s2, size_t n)
{
    int t;
    size_t i;

    for (i = 0; i < n; i++) {
        t = qp_tolower(s1[i]) - qp_tolower(s2[i]);
        if (t != 0)
            return t;
        if (s1[i] == '\0')
            return 0;
    }
    return 0;
}

#undef strlen
#undef strchr
#undef strncmp
#define strlen qp_strlen
#define strchr qp_strchr
#define strncmp qp_strncmp
#define OPENSSL_strncasecmp qp_strncasecmp

/* Check if |pre|, which must be a string literal, is a prefix of |str| */
#define HAS_PREFIX(str, pre) (strncmp(str, pre "", sizeof(pre) - 1) == 0)
/* Check if the string literal |p| is a case-insensitive prefix of |s| */
#define HAS_CASE_PREFIX(s, p) (OPENSSL_strncasecmp(s, p "", sizeof(p) - 1) == 0)

#endif
