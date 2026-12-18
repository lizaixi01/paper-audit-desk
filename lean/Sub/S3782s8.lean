import Audit.A3782
import Audit.A3782s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3782s8

open scoped BigOperators

theorem code_eq {F : Type} [Field F] {n : ℕ} (k t h : ℕ) (α v : Fin n → F) (η : F) :
    Audit.A3782.tgrsCode k α v t h η = Audit.A3782s8.code k t h α v η := by
  unfold Audit.A3782.tgrsCode Audit.A3782s8.code
  apply congrArg LinearMap.range
  apply LinearMap.ext
  intro a
  funext j
  change v j * (∑ i : Fin k, a i * α j ^ (i : ℕ) +
      (if hh : h < k then η * a ⟨h,hh⟩ * α j ^ (k - 1 + t) else 0)) = _
  unfold Audit.A3782s8.evaluationMap
  rw [LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.add_apply]
  unfold Audit.A3782s8.polynomialPart Audit.A3782s8.twistedPart
  rw [LinearMap.sum_apply]
  have hp : (∑ i : Fin k, ((LinearMap.mulRight F (α j ^ (i : ℕ))).comp (LinearMap.proj i)) a)
      = ∑ i : Fin k, a i * α j ^ (i : ℕ) := Finset.sum_congr rfl (fun i _ => rfl)
  rw [hp]
  by_cases hh : h < k
  · rw [dif_pos hh,dif_pos hh]
    rfl
  · rw [dif_neg hh,dif_neg hh]
    rfl

theorem self_iff {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    C = Audit.A3782.dualCode C ↔ Audit.A3782s8.selfDual C := by
  unfold Audit.A3782s8.selfDual
  constructor
  · intro h z
    change z ∈ C ↔ z ∈ Audit.A3782.dualCode C
    rw [← h]
  · intro h
    apply Submodule.ext
    exact h

theorem defect_iff {F : Type} [Field F] [DecidableEq F] {n : ℕ} (C : Submodule F (Fin n → F))
    (m : ℕ) (hC : C = Audit.A3782.dualCode C) :
    Audit.A3782.isMMDS C m ↔ Audit.A3782s8.defect C = (m : ℤ) := by
  unfold Audit.A3782.isMMDS
  rw [← hC]
  exact ⟨fun h => h.1,fun h => ⟨h,h⟩⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3782.claim_8 ↔ Audit.A3782s8.claim_1 := by
  unfold Audit.A3782.claim_8 Audit.A3782s8.claim_1
  dsimp only
  constructor
  · intro H t k s m ht hk hs hm hsm ht2 F _ _ _ hF K hK α hα hαK η hη hηK
    obtain ⟨h1,h2⟩ := H t k s m ht hk hs hm hsm ht2 F hF K hK α hα hαK η hη hηK
    rw [code_eq] at h1 h2
    exact ⟨(self_iff _).mp h1,(defect_iff _ 0 h1).mp h2⟩
  · intro H t k s m ht hk hs hm hsm ht2 F _ _ _ hF K hK α hα hαK η hη hηK
    obtain ⟨h1,h2⟩ := H t k s m ht hk hs hm hsm ht2 F hF K hK α hα hαK η hη hηK
    rw [code_eq]
    have he := (self_iff _).mpr h1
    exact ⟨he,(defect_iff _ 0 he).mpr h2⟩

end Sub.S3782s8
