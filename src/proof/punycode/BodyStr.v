(* The bodies of the string functions of the punycode unit (the static functions of the header shim
   patch/include/internal/common.h that crypto/punycode.c calls), under Punycode.CS. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import OpensslPunycode.proof.common.Bytes.
Require Import OpensslPunycode.proof.punycode.PunySpec.
Require Import OpensslPunycode.punycode.code.
Require Import OpensslPunycode.proof.punycode.BodyQpStrlen.
Require Import OpensslPunycode.proof.punycode.BodyQpStrchr.
Require Import OpensslPunycode.proof.punycode.BodyQpTolower.
Require Import OpensslPunycode.proof.punycode.BodyQpStrncasecmp.

Lemma str_bodies :
  semax_body Vprog Gprog_none f_qp_strlen qp_strlen_spec /\
  semax_body Vprog Gprog_none f_qp_strchr qp_strchr_spec /\
  semax_body Vprog Gprog_none f_qp_tolower qp_tolower_spec /\
  semax_body Vprog Gprog_strncasecmp f_qp_strncasecmp qp_strncasecmp_spec.
Proof.
  split; [exact body_qp_strlen_ | ].
  split; [exact body_qp_strchr_ | ].
  split; [exact body_qp_tolower_ | ].
  exact body_qp_strncasecmp_.
Qed.

Definition body_qp_strlen : semax_body Vprog Gprog_none f_qp_strlen qp_strlen_spec :=
  proj1 str_bodies.
Definition body_qp_strchr : semax_body Vprog Gprog_none f_qp_strchr qp_strchr_spec :=
  proj1 (proj2 str_bodies).
Definition body_qp_tolower : semax_body Vprog Gprog_none f_qp_tolower qp_tolower_spec :=
  proj1 (proj2 (proj2 str_bodies)).
Definition body_qp_strncasecmp : semax_body Vprog Gprog_strncasecmp f_qp_strncasecmp qp_strncasecmp_spec :=
  proj2 (proj2 (proj2 str_bodies)).
