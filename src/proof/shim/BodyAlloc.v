(* The body of CRYPTO_zalloc (patch/shim/ossl_shim.c). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import QuickProof.Env.
Require Import OpensslPunycode.proof.common.Bytes.
Require Import OpensslPunycode.proof.shim.ShimSpec.
Require Import OpensslPunycode.shim.code.

Local Open Scope logic.

Lemma body_CRYPTO_zalloc_: semax_body Vprog Gprog_zalloc f_CRYPTO_zalloc CRYPTO_zalloc_spec.
Proof.
  start_function.
  unfold shim_state. destruct H1 as (Hfn & Hzf & Hlive). Intros.
  forward.
  forward_if (EX r: val, EX fn': Z,
     PROP (fn' = 0 /\ (fn <> 0 -> r = nullval) /\ (num = 0 -> r = nullval))
     LOCAL (temp _ret r; gvars gv; temp _num (Vlong (Int64.repr num)))
     SEP (data_at Ews tint (Vint (Int.repr fn')) (gv _ossl_shim_fail_next);
          data_at Ews tint (Vint (Int.repr zf)) (gv _ossl_shim_zalloc_failed);
          data_at Ews tlong (Vlong (Int64.repr live)) (gv _ossl_shim_live); shim_impl gv; mem_mgr gv;
          if eq_dec r nullval then emp else malloc_token Ews (tarray tuchar num) r * data_at_ Ews (tarray tuchar num) r)).
  - forward. forward. Exists nullval 0. entailer!.
  - forward_call (gv, num, file, line).
    Intros r. forward. Exists r 0. entailer!.
  - Intros r fn'. subst fn'.
    match goal with Hq: fn <> 0 -> r = nullval |- _ => rename Hq into Hr end.
    match goal with Hq: num = 0 -> r = nullval |- _ => rename Hq into Hr0 end.
    destruct (eq_dec r nullval) as [Er | Er].
    + subst r.
      forward_if (PROP () LOCAL (temp _ret nullval)
        SEP (data_at Ews tint (Vint (Int.repr 0)) (gv _ossl_shim_fail_next);
             data_at Ews tint (Vint (Int.repr 1)) (gv _ossl_shim_zalloc_failed);
             data_at Ews tlong (Vlong (Int64.repr live)) (gv _ossl_shim_live); shim_impl gv; mem_mgr gv)).
      { exfalso; first [discriminate | auto]. }
      { forward. entailer!. }
      forward. Exists nullval 0 1 live. unfold shim_state, zalloc_outcome.
      entailer!. destruct (Z.eq_dec num 0); auto. destruct (Z.eq_dec fn 0); auto.
    + Intros.
      forward_if (PROP () LOCAL (temp _ret r)
        SEP (data_at Ews tint (Vint (Int.repr 0)) (gv _ossl_shim_fail_next);
             data_at Ews tint (Vint (Int.repr zf)) (gv _ossl_shim_zalloc_failed);
             data_at Ews tlong (Vlong (Int64.repr (live + 1))) (gv _ossl_shim_live); shim_impl gv; mem_mgr gv;
             zblock num r)).
      2: { exfalso; first [discriminate | auto]. }
      assert (Hn: num <> 0) by (intro E; apply Er; auto).
      forward_call (Ews, r, Zrepeat Vundef num, 0, num).
      { unfold arr0. rewrite if_false by auto. rewrite (QuickProof.Assembly.data_at_tuchar_cs _ CS). unfold data_at_, field_at_.
        simpl default_val. cancel. }
      { list_solve. }
      unfold arr0. rewrite if_false by auto. rewrite (QuickProof.Assembly.data_at_tuchar_cs _ CS).
      forward. forward.
      { entailer!. unfold zblock. change (0 mod 256) with 0. cancel. }
      forward.
      Exists r 0 zf (live + 1). unfold shim_state, zalloc_outcome.
      assert (Hfn0: fn = 0) by (destruct (Z.eq_dec fn 0); auto; exfalso; auto).
      rewrite if_false by auto. rewrite if_true by auto.
      entailer!.
      rewrite if_false by auto. cancel.
Qed.
