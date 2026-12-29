import Mathlib
import Audit.A3549
import Audit.A3549s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s6

open Audit.A3549 Audit.A3549s6

private theorem transport {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra C D] (f : A ≃+* C) (g : B ≃+* D)
    (compat : ∀ a, g (algebraMap A B a) = algebraMap C D (f a)) :
    Module.Finite A B ↔ Module.Finite C D := by
  rw [← RingHom.finite_algebraMap,← RingHom.finite_algebraMap]
  have v : g.toRingHom.comp (algebraMap A B) = (algebraMap C D).comp f.toRingHom := by
    ext a
    exact compat a
  constructor
  · intro h
    have e := (RingHom.Finite.of_surjective g.toRingHom g.surjective).comp h
    rw [v] at e
    exact RingHom.Finite.of_comp_finite e
  · intro h
    have e := (RingHom.Finite.of_surjective g.symm.toRingHom g.symm.surjective).comp
      (h.comp (RingHom.Finite.of_surjective f.toRingHom f.surjective))
    rw [← v] at e
    have eq : g.symm.toRingHom.comp (g.toRingHom.comp (algebraMap A B)) = algebraMap A B := by
      ext a
      exact g.symm_apply_apply _
    rwa [eq] at e

variable (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (h : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E)

private def plus : RPlusE R E h ≃+* RplusE R E h where
  toFun z := ⟨z.1, by
    obtain ⟨r,e,a,b⟩ := z.2
    exact ⟨r,e,a,b.symm⟩⟩
  invFun z := ⟨z.1, by
    obtain ⟨r,e,a,b⟩ := z.2
    exact ⟨r,e,a,b.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def dup : RJoinE R E h ≃+* AmalDup R E h where
  toFun z := ⟨(z.1.1,z.1.2.1), by
    obtain ⟨r,e,a,b,c⟩ := z.2
    refine ⟨e,a,?_⟩
    change algebraMap R (TotFrac R) z.1.1 + e = _
    rw [b]
    exact c.symm⟩
  invFun z := by
    have u : z.1.2 ∈ RPlusE R E h := by
      obtain ⟨e,a,b⟩ := z.2
      exact ⟨z.1.1,e,a,b.symm⟩
    refine ⟨(z.1.1,⟨z.1.2,u⟩),?_⟩
    obtain ⟨e,a,b⟩ := z.2
    exact ⟨z.1.1,e,a,rfl,b.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem translated :
    Module.Finite (RJoinE R E h) (R × RPlusE R E h) ↔
      Module.Finite (AmalDup R E h) (R × RplusE R E h) :=
  transport (dup R E h) (RingEquiv.prodCongr (RingEquiv.refl R) (plus R E h)) (fun _ => rfl)

theorem solution : Audit.A3549.claim_6 ↔ Audit.A3549s6.claim_1 := by
  unfold Audit.A3549.claim_6 Audit.A3549s6.claim_1
  apply forall_congr'
  intro A
  apply forall_congr'
  intro inst
  apply forall_congr'
  intro U
  apply forall_congr'
  intro v
  have eq := ringKrullDim_eq_of_ringEquiv (dup A U v)
  have eq' := ringKrullDim_eq_of_ringEquiv (plus A U v)
  have eq'' := ringKrullDim_eq_of_ringEquiv (RingEquiv.prodCongr (RingEquiv.refl A) (plus A U v))
  rw [translated,eq,eq',eq'']
  constructor
  · rintro ⟨f,_,a,b⟩
    haveI := f
    exact ⟨f,(Algebra.IsIntegral.of_finite _ _).isIntegral,a,b⟩
  · rintro ⟨f,_,a,b⟩
    haveI := (translated A U v).mpr f
    exact ⟨f,Algebra.IsIntegral.of_finite _ _,a,b⟩

end Sub.S3549s6
