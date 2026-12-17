import Mathlib
import Audit.A2823
import Audit.A2823s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s16

open scoped Matrix BigOperators

set_option maxHeartbeats 100000 in
private theorem trace_agrees {F : Type} [Field F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) :
    Audit.A2823.traceProd M N = Audit.A2823s16.traceProduct M N := by
  unfold Audit.A2823.traceProd Audit.A2823s16.traceProduct Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change (M * Nᵀ) i i = _
  rw [Matrix.mul_apply]
  rfl

set_option maxHeartbeats 100000 in
private theorem dual_agrees {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Audit.A2823.delsarteDual C = Audit.A2823s16.dualCode C := by
  apply Submodule.ext
  intro N
  change (∀ M ∈ C, Audit.A2823.traceProd M N = 0) ↔
    (∀ M ∈ C, Audit.A2823s16.traceProduct M N = 0)
  constructor
  · intro h M hM
    rw [← trace_agrees M N]
    exact h M hM
  · intro h M hM
    rw [trace_agrees M N]
    exact h M hM

set_option maxHeartbeats 100000 in
private theorem minimum_rank_agrees {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Audit.A2823.minrk C = Audit.A2823s16.minrk C := by
  unfold Audit.A2823.minrk Audit.A2823s16.minrk
  apply congrArg (sInf : Set ℕ → ℕ)
  apply Set.ext
  intro d
  constructor
  · rintro ⟨M, hM, he, hp⟩
    exact ⟨M, hM, he.symm ▸ hp, he⟩
  · rintro ⟨M, hM, hp, he⟩
    exact ⟨M, hM, he, he ▸ hp⟩

set_option maxHeartbeats 100000 in
private theorem optimal_agrees {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Audit.A2823.IsMRD C ↔ Audit.A2823s16.isMRD C := by
  unfold Audit.A2823.IsMRD Audit.A2823s16.isMRD
  rw [minimum_rank_agrees C]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_16 ↔ Audit.A2823s16.claim_1 := by
  unfold Audit.A2823.claim_16 Audit.A2823s16.claim_1
  constructor
  · intro first F _ _ k m hk hm C hbot htop
    have h := first F k m hk hm C hbot htop
    rw [dual_agrees C, minimum_rank_agrees (Audit.A2823s16.dualCode C),
      minimum_rank_agrees C, optimal_agrees C] at h
    exact h
  · intro second F _ _ k m hk hm C hbot htop
    rw [dual_agrees C, minimum_rank_agrees (Audit.A2823s16.dualCode C),
      minimum_rank_agrees C, optimal_agrees C]
    exact second F k m hk hm C hbot htop

end Sub.S2823s16
