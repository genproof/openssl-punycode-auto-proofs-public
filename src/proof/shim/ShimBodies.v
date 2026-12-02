(* The bodies of the shim unit (patch/shim/ossl_shim.c), under Shim.CS.  CRYPTO_set_mem_functions, buf_realloc and
   sec_alloc_realloc are reached by no law (they get VST's vacuous specification in each law's assembly). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import QuickProof.Env.
Require Import OpensslPunycode.proof.common.Bytes.
Require Import OpensslPunycode.proof.shim.ShimSpec.
Require Import OpensslPunycode.shim.code.
Require Import OpensslPunycode.proof.shim.BodyMalloc.
Require Import OpensslPunycode.proof.shim.BodyAlloc.
Require Import OpensslPunycode.proof.shim.BodyFree.

Local Open Scope logic.

Lemma body_BUF_MEM_grow_: semax_body Vprog Gprog_none f_BUF_MEM_grow BUF_MEM_grow_spec.
Proof. start_function. contradiction. Qed.

Lemma shim_bodies :
  semax_body Vprog Gprog_malloc f_CRYPTO_malloc CRYPTO_malloc_spec /\
  semax_body Vprog Gprog_zalloc f_CRYPTO_zalloc CRYPTO_zalloc_spec /\
  semax_body Vprog Gprog_free f_CRYPTO_free CRYPTO_free_spec /\
  semax_body Vprog Gprog_none f_BUF_MEM_grow BUF_MEM_grow_spec.
Proof.
  split; [exact body_CRYPTO_malloc_ | ].
  split; [exact body_CRYPTO_zalloc_ | ].
  split; [exact body_CRYPTO_free_ | ].
  exact body_BUF_MEM_grow_.
Qed.

Definition body_CRYPTO_malloc : semax_body Vprog Gprog_malloc f_CRYPTO_malloc CRYPTO_malloc_spec :=
  proj1 shim_bodies.
Definition body_CRYPTO_zalloc : semax_body Vprog Gprog_zalloc f_CRYPTO_zalloc CRYPTO_zalloc_spec :=
  proj1 (proj2 shim_bodies).
Definition body_CRYPTO_free : semax_body Vprog Gprog_free f_CRYPTO_free CRYPTO_free_spec :=
  proj1 (proj2 (proj2 shim_bodies)).
Definition body_BUF_MEM_grow : semax_body Vprog Gprog_none f_BUF_MEM_grow BUF_MEM_grow_spec :=
  proj2 (proj2 (proj2 shim_bodies)).
