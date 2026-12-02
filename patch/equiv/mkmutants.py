#!/usr/bin/env python3
"""mkmutants.py OUTDIR: one directory per mutant, holding mutated copies of the file it changes."""
import os,sys,shutil
R=os.environ['REPO']
out=sys.argv[1]
P=open(os.environ['PUNY']).read()
UP=open(os.environ['W']+'/var/punycode_U.c').read()
E=open(R+'/patch/units/packet_ext.c').read()
S=open(R+'/patch/shim/ossl_shim.c').read()
C=open(R+'/patch/include/internal/common.h').read()
def rep(s,a,b):
    assert s.count(a)>=1,a
    return s.replace(a,b,1)
END="    /* quickproof: end: */\n"
D1='HAS_CASE_PREFIX' in P
X='if (!HAS_CASE_PREFIX(inptr, "xn--"))' if D1 else 'if (!HAS_PREFIX(inptr, "xn--"))'
M={
 # the patched file: each must be seen against upstream
 'm01_nul_after_fail':('p',lambda s:rep(s,"if (result != -1 && !WPACKET_put_bytes_u8(&pkt, '\\0'))","if (!WPACKET_put_bytes_u8(&pkt, '\\0'))")),
 'm02_no_break':('p',lambda s:rep(s,"if (result == -1) /* quickproof: the goto end of the loop above */\n                break;","if (0)\n                break;")),
 'm03_copy_short':('p',lambda s:rep(s,'for (gp_j = written_out; gp_j > i; gp_j--)','for (gp_j = written_out; gp_j > i + 1; gp_j--)')),
 'm04_copy_forward':('p',lambda s:rep(s,'for (gp_j = written_out; gp_j > i; gp_j--)','for (gp_j = i + 1; gp_j <= written_out; gp_j++)')),
 'm05_d1_toggled':('p',lambda s:rep(s,X,'if (!HAS_PREFIX(inptr, "xn--"))' if D1 else 'if (!((inptr[0] == \'x\' || inptr[0] == \'X\') && (inptr[1] == \'n\' || inptr[1] == \'N\') && inptr[2] == \'-\' && inptr[3] == \'-\'))')),
 'm06_d1_only_XN':('p',lambda s:rep(s,X,'if (!HAS_PREFIX(inptr, "xn--") && !HAS_PREFIX(inptr, "XN--"))')),
 'm07_d1_wider_3chars':('p',lambda s:rep(s,X,X.replace('"xn--"','"xn-"'))),
 'm14_d1_first_label_only':('p',lambda s:rep(s,X,'if (!(inptr == in ? HAS_CASE_PREFIX(inptr, "xn--") : HAS_PREFIX(inptr, "xn--")))' if D1 else 'if (!(inptr == in ? HAS_PREFIX(inptr, "xn-") : HAS_PREFIX(inptr, "xn--")))')),
 'm08_byte_past_end':('p',lambda s:rep(s,END,"    if (result == 1 && pkt.written < outlen) out[pkt.written] = 0x55;\n"+END)),
 'm09_scribble_on_failure':('p',lambda s:rep(s,END,"    if (result == -1 && pkt.written > 0) out[0] = 0;\n"+END)),
 'm10_extra_allocation':('p',lambda s:rep(s,END,"#ifdef OPENSSL_BUILDING_OPENSSL\n    { extern void *CRYPTO_malloc(size_t, const char *, int); extern void CRYPTO_free(void *, const char *, int); CRYPTO_free(CRYPTO_malloc(8, __FILE__, __LINE__), __FILE__, __LINE__); }\n#endif\n"+END)),
 'm11_extra_error_entry':('p',lambda s:rep(rep(s,'#include "internal/packet.h" /* for WPACKET */\n','#include "internal/packet.h" /* for WPACKET */\n#ifdef OPENSSL_BUILDING_OPENSSL\n#include <openssl/err.h>\n#endif\n'),END,"#ifdef OPENSSL_BUILDING_OPENSSL\n    if (result == -1) ERR_raise(ERR_LIB_CRYPTO, ERR_R_INTERNAL_ERROR);\n#endif\n"+END)),
 'm12_label_buf_511':('p',lambda s:rep(s,'#define LABEL_BUF_SIZE 512','#define LABEL_BUF_SIZE 511')),
 'm13_olen_on_failure':('p',lambda s:rep(s,'            if (digit < 0)\n                return 0;\n','            if (digit < 0) {\n                *pout_length = written_out;\n                return 0;\n            }\n')),
 # the shim and the extract: each must be seen against the real library
 'm21_strlen_signed':('h',lambda s:rep(s,"while (s[n] != '\\0')","while (s[n] > '\\0')")),
 'm22_strchr_stops_high':('h',lambda s:rep(s,"        if (s[i] == '\\0')\n            return NULL;\n        i++;","        if (s[i] == '\\0' || s[i] == (char)0xFF)\n            return NULL;\n        i++;")),
 'm23_prefix_compare':('h',lambda s:rep(s,"return (c >= 'A' && c <= 'Z') ? c ^ 0x20 : c;","return c == 0x0D ? '-' : (c >= 'A' && c <= 'Z') ? c ^ 0x20 : c;") if D1 else rep(s,"if (c1 != c2)\n            return c1 < c2 ? -1 : 1;","if ((c1 | 0x20) != (c2 | 0x20))\n            return c1 < c2 ? -1 : 1;")),
 'm24_no_memset':('s',lambda s:rep(s,'        memset(ret, 0, num);\n','')),
 'm25_no_free':('s',lambda s:rep(s,'    free(str);\n}','}')),
 'm26_file_line_dropped':('s',lambda s:rep(s,'ptr = malloc_impl(num, file, line);','ptr = malloc_impl(num, "", 0);')),
 'm27_free_skips_hook':('s',lambda s:rep(s,'    if (free_impl != CRYPTO_free) {\n        free_impl(str, file, line);\n        return;\n    }\n','')),
 'm30_endfirst_set':('e',lambda s:rep(s,'pkt->endfirst = 0;','pkt->endfirst = 1;')),
 'm31_maxsize_off':('e',lambda s:rep(s,'if (pkt->maxsize - pkt->written < len)','if (pkt->maxsize - pkt->written <= len)')),
 'm32_no_len_check':('e',lambda s:rep(s,'if (!ossl_assert(buf != NULL && len > 0))','if (!ossl_assert(buf != NULL))')),
 'm33_line_moved':('e',lambda s:rep(s,'#line 103 "crypto/packet.c"','#line 104 "crypto/packet.c"')),
 # data only, on one side only: these fail if two sides share a datum, as ASan's COMDATs can make them (a mutant in code cannot show that)
 'm50_data_literal_U':('U_only',lambda s:rep(s,'(inptr, "xn--"))','(inptr, "xm--"))')),
 'm51_data_literal_P':('P_only',lambda s:rep(s,'(inptr, "xn--"))','(inptr, "xm--"))')),
 'm52_data_literal_V':('V_only',lambda s:rep(s,'(inptr, "xn--"))','(inptr, "xm--"))')),
 'm53_data_knob_V':('V_shim',lambda s:rep(s,'int ossl_shim_fail_next;','int ossl_shim_fail_next = 1;')),
 'm54_data_knob_H':('H_shim',lambda s:rep(s,'int ossl_shim_fail_next;','int ossl_shim_fail_next = 1;')),
 'm55_data_customize_H':('H_shim',lambda s:rep(s,'static int allow_customize = 1;','static int allow_customize = 0;')),
 # only adv.c mem or bufmem can see these
 'm40_allow_customize_kept':('s',lambda s:rep(s,'        allow_customize = 0;\n','')),
 'm41_copy_short':('s',lambda s:rep(s,'memcpy(ret, str->data, str->length);\n        free(str->data);','memcpy(ret, str->data, str->length ? str->length - 1 : 0);\n        free(str->data);')),
 'm42_secure_not_cleansed_line':('s',lambda s:rep(s,'"crypto/buffer/buffer.c", 64','"crypto/buffer/buffer.c", 65')),
 'm43_growth_formula':('s',lambda s:rep(s,'n = (len + 3) / 3 * 4;','n = (len + 3) / 3 * 4 + 1;')),
}
names=[]
for n,(k,f) in M.items():
    d=os.path.join(out,n); shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    src={'p':P,'e':E,'s':S,'h':C,'U_only':UP,'P_only':P,'V_only':P,'V_shim':S,'H_shim':S}[k]
    res=f(src)
    assert res!=src,n
    if '_' in k:
        open(os.path.join(d,k+'.c'),'w').write(res)
    elif k=='h':
        os.makedirs(os.path.join(d,'inc','internal'))
        open(os.path.join(d,'inc','internal','common.h'),'w').write(res)
    else:
        open(os.path.join(d,{'p':'punycode.c','e':'packet_ext.c','s':'ossl_shim.c'}[k]),'w').write(res)
    names.append(n)
print(' '.join(names))
