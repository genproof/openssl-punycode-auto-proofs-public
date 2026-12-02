(* The body of qp_tolower (patch/include/internal/common.h: crypto/ctype.c's ossl_tolower on ASCII, a static
   function of the punycode unit). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import QuickProof.Env.
Require Import OpensslPunycode.proof.common.Bytes.
Require Import OpensslPunycode.proof.punycode.PunySpec.
Require Import OpensslPunycode.punycode.code.
Require Import OpensslPunycode.proof.punycode.StrLemmas.

Local Open Scope logic.

Lemma body_qp_tolower_: semax_body Vprog Gprog_none f_qp_tolower qp_tolower_spec.
Proof.
  start_function.
  forward_if (PROP () LOCAL (temp _t'1 (Vint (if andb (65 <=? c) (c <=? 90) then Int.one else Int.zero)); temp _c (Vint (Int.repr c))) SEP ()).
  - forward. entailer!. replace (65 <=? c) with true by (symmetry; apply Z.leb_le; lia). simpl.
    destruct (zlt 90 c); [replace (c <=? 90) with false by (symmetry; apply Z.leb_gt; lia)
                         | replace (c <=? 90) with true by (symmetry; apply Z.leb_le; lia)]; reflexivity.
  - forward. entailer!. destruct (65 <=? c) eqn:E2; [apply Z.leb_le in E2; lia | reflexivity].
  - destruct (Z_lt_dec c 65); [ | destruct (Z_le_dec c 90)].
    + assert (Ht: tolower c = c) by (unfold tolower; replace (65 <=? c) with false by (symmetry; apply Z.leb_gt; lia); auto).
      replace (65 <=? c) with false by (symmetry; apply Z.leb_gt; lia). simpl.
      forward_if (PROP () LOCAL (temp _t'2 (Vint (Int.repr c))) SEP ()). { exfalso; first [discriminate | auto]. } forward. entailer!.
      forward; rewrite Ht; entailer!.
    + assert (Ht: tolower c = c + 32) by (unfold tolower; replace (65 <=? c) with true by (symmetry; apply Z.leb_le; lia);
        replace (c <=? 90) with true by (symmetry; apply Z.leb_le; lia); auto).
      replace (65 <=? c) with true by (symmetry; apply Z.leb_le; lia).
      replace (c <=? 90) with true by (symmetry; apply Z.leb_le; lia). simpl.
      forward_if (PROP () LOCAL (temp _t'2 (Vint (Int.repr (c + 32)))) SEP ()).
      forward. rewrite xor32 by lia. entailer!. { exfalso; first [discriminate | auto]. }
      forward; rewrite Ht; entailer!.
    + assert (Ht: tolower c = c) by (unfold tolower; replace (65 <=? c) with true by (symmetry; apply Z.leb_le; lia);
        replace (c <=? 90) with false by (symmetry; apply Z.leb_gt; lia); auto).
      replace (65 <=? c) with true by (symmetry; apply Z.leb_le; lia).
      replace (c <=? 90) with false by (symmetry; apply Z.leb_gt; lia). simpl.
      forward_if (PROP () LOCAL (temp _t'2 (Vint (Int.repr c))) SEP ()). { exfalso; first [discriminate | auto]. } forward. entailer!.
      forward; rewrite Ht; entailer!.
Qed.
