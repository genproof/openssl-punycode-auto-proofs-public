(* The body of CRYPTO_malloc (patch/shim/ossl_shim.c, crypto/mem.c's text).  malloc_impl is CRYPTO_malloc itself
   (shim_impl), so the test malloc_impl != CRYPTO_malloc is false and the call through the pointer is never made;
   the comparison is defined because a function's address is a valid pointer (func_ptr_valid_pointer). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import QuickProof.Env.
Require Import OpensslPunycode.proof.common.Bytes.
Require Import OpensslPunycode.proof.shim.ShimSpec.
Require Import OpensslPunycode.shim.code.

Local Open Scope logic.

Lemma body_CRYPTO_malloc_: semax_body Vprog Gprog_malloc f_CRYPTO_malloc CRYPTO_malloc_spec.
Proof.
  start_function.
  unfold shim_impl. Intros a.
  make_func_ptr _CRYPTO_malloc.
  assert_PROP (isptr (gv _CRYPTO_malloc)) as Hp. { entailer!. }
  forward.
  forward_if.
  { contradiction. }
  sep_apply func_ptr'_emp.
  forward_if.
  { forward. Exists nullval. unfold shim_impl. Exists a. entailer!. }
  assert (Hn: num <> 0) by (intro; subst; auto).
  forward.
  forward_if (PROP () LOCAL (temp _num (Vlong (Int64.repr num)); gvars gv)
    SEP (EX a': int, data_at Ews tint (Vint a') (gv _allow_customize);
         data_at Ews (tptr t_malloc_fn) (gv _CRYPTO_malloc) (gv _malloc_impl);
         data_at Ews (tptr t_free_fn) (gv _CRYPTO_free) (gv _free_impl); mem_mgr gv)).
  { forward. Exists Int.zero. entailer!. }
  { forward. Exists a. entailer!. }
  Intros a'.
  forward_call (tarray tuchar num, gv).
  { simpl. rewrite ?Z.max_r by lia. repeat split; auto; try rep_lia. }
  Intros r. forward.
  Exists r. unfold shim_impl. Exists a'. entailer!.
Qed.
