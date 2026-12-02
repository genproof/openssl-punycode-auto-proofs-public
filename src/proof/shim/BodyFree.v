(* The body of CRYPTO_free (patch/shim/ossl_shim.c, crypto/mem.c's text).  free_impl is CRYPTO_free itself
   (shim_impl), so the call through the pointer is never made, and free(NULL) is nothing. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import QuickProof.Env.
Require Import OpensslPunycode.proof.common.Bytes.
Require Import OpensslPunycode.proof.shim.ShimSpec.
Require Import OpensslPunycode.shim.code.

Local Open Scope logic.

Lemma shim_impl_fold gv a:
  data_at Ews tint (Vint a) (gv _allow_customize) * data_at Ews (tptr t_malloc_fn) (gv _CRYPTO_malloc) (gv _malloc_impl) *
  data_at Ews (tptr t_free_fn) (gv _CRYPTO_free) (gv _free_impl) |-- shim_impl gv.
Proof. unfold shim_impl. Exists a. cancel. Qed.

(* After the counter: free_impl == CRYPTO_free, then free(p). *)
Ltac free_tail gv :=
  make_func_ptr _CRYPTO_free;
  assert_PROP (isptr (gv _CRYPTO_free)) as Hpf; [ entailer! | ];
  forward;
  forward_if; [ contradiction | ];
  sep_apply func_ptr'_emp.

Lemma body_CRYPTO_free_: semax_body Vprog Gprog_free f_CRYPTO_free CRYPTO_free_spec.
Proof.
  start_function.
  unfold shim_state, shim_impl. destruct H1 as (Hfn & Hzf & Hlive). Intros a.
  destruct (eq_dec p nullval) as [E | E].
  - subst p.
    forward_if (PROP () LOCAL (temp _str nullval; gvars gv)
      SEP (data_at Ews tint (Vint (Int.repr fn)) (gv _ossl_shim_fail_next);
           data_at Ews tint (Vint (Int.repr zf)) (gv _ossl_shim_zalloc_failed);
           data_at Ews tlong (Vlong (Int64.repr live)) (gv _ossl_shim_live);
           data_at Ews tint (Vint a) (gv _allow_customize);
           data_at Ews (tptr t_malloc_fn) (gv _CRYPTO_malloc) (gv _malloc_impl);
           data_at Ews (tptr t_free_fn) (gv _CRYPTO_free) (gv _free_impl); mem_mgr gv)).
    { exfalso; first [discriminate | contradiction | auto]. }
    { forward. entailer!. }
    free_tail gv.
    forward_call (tarray tuchar n, nullval, gv).
    { rewrite if_true by auto. cancel. }
    fold (shim_impl gv). sep_apply (shim_impl_fold gv a). entailer!. unfold shim_state. cancel.
  - Intros.
    forward_if (PROP () LOCAL (temp _str p; gvars gv)
      SEP (data_at Ews tint (Vint (Int.repr fn)) (gv _ossl_shim_fail_next);
           data_at Ews tint (Vint (Int.repr zf)) (gv _ossl_shim_zalloc_failed);
           data_at Ews tlong (Vlong (Int64.repr (live - 1))) (gv _ossl_shim_live);
           data_at Ews tint (Vint a) (gv _allow_customize);
           data_at Ews (tptr t_malloc_fn) (gv _CRYPTO_malloc) (gv _malloc_impl);
           data_at Ews (tptr t_free_fn) (gv _CRYPTO_free) (gv _free_impl); mem_mgr gv;
           malloc_token Ews (tarray tuchar n) p; data_at_ Ews (tarray tuchar n) p)).
    { forward. forward. entailer!. }
    { exfalso; first [contradiction | auto]. }
    free_tail gv.
    forward_call (tarray tuchar n, p, gv).
    { rewrite if_false by auto. cancel. }
    fold (shim_impl gv). sep_apply (shim_impl_fold gv a). entailer!. unfold shim_state. cancel.
Qed.
