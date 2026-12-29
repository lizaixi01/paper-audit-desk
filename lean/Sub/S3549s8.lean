import Mathlib
import Audit.A3549
import Audit.A3549s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s8

open Audit.A3549 Audit.A3549s8

variable (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (h : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E)

private def emb : RJoinE R E h →+* R × FractionRing R :=
  ((RingHom.id R).prodMap (RPlusE R E h).subtype).comp (RJoinE R E h).subtype

private theorem onto : RjoinE R E = (emb R E h).range := by
  unfold RjoinE
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro p ⟨r,e,he,rfl⟩
    have v : algebraMap R (FractionRing R) r + e ∈ RPlusE R E h := ⟨r,e,he,rfl⟩
    exact ⟨⟨(r,⟨_,v⟩),r,e,he,rfl,rfl⟩,rfl⟩
  · rintro p ⟨z,rfl⟩
    obtain ⟨r,e,u,a,b⟩ := z.2
    exact Subring.subset_closure (show ∃ r : R, ∃ e ∈ E,
      emb R E h z = (r,algebraMap R (FractionRing R) r + e) from ⟨r,e,u,Prod.ext a b⟩)

private noncomputable def dup : RJoinE R E h ≃+* RjoinE R E := by
  refine RingEquiv.trans (RingEquiv.ofBijective (emb R E h).rangeRestrict ?_)
    (RingEquiv.subringCongr (onto R E h).symm)
  constructor
  · intro x y p
    have q := congrArg Subtype.val p
    apply Subtype.ext
    have u := congrArg (fun t : R × FractionRing R => t.1) q
    have v := congrArg (fun t : R × FractionRing R => t.2) q
    exact Prod.ext u (Subtype.ext v)
  · rintro ⟨z,x,rfl⟩
    exact ⟨x,rfl⟩
private theorem noeth {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsNoetherianRing A ↔ IsNoetherianRing B := by
  constructor
  · intro u
    exact isNoetherianRing_of_ringEquiv _ e
  · intro u
    exact isNoetherianRing_of_ringEquiv _ e.symm


theorem solution : Audit.A3549.claim_8 ↔ Audit.A3549s8.claim_1 := by
  unfold Audit.A3549.claim_8 Audit.A3549s8.claim_1
  apply forall_congr'
  intro A
  apply forall_congr'
  intro inst
  apply forall_congr'
  intro U
  apply forall_congr'
  intro v
  have p : RplusE A U = RPlusE A U v := Subring.closure_eq (RPlusE A U v)
  have q : RplusEmod A U = (RPlusESubalgebra A U v).toSubmodule := Submodule.span_eq (RPlusESubalgebra A U v).toSubmodule
  have q' : IsNoetherian A (RplusEmod A U) ↔ IsNoetherian A (RPlusESubalgebra A U v) := by
    rw [q]
    exact (RPlusESubalgebra A U v).toSubmoduleEquiv.isNoetherian_iff
  rw [p, q', noeth (dup A U v)]
  simp only [Algebra.smul_def]
  try rfl

end Sub.S3549s8
