import Mathlib
import Audit.A10265
import Audit.A10265s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s15

open Audit.A10265 Audit.A10265s15

theorem translateE (τ s a b : ℝ) : pairE τ s a b = reducedEnergy τ s a b := by
  unfold pairE reducedEnergy
  ring

theorem translate_deriv (h : Audit.A10265s15.claim_1) (τ s a b : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun x => pairE τ s x b) (-(b * (s-a*b) / τ)) a ∧
    HasDerivAt (fun y => pairE τ s a y) (-(a * (s-a*b) / τ)) b := by
  rcases le_total 0 s with hs | hs
  · simp only [translateE]
    exact h τ s a b hτ hs
  · have L := (h τ (-s) a (-b) hτ (neg_nonneg.mpr hs)).1
    have R := (h τ (-s) (-a) b hτ (neg_nonneg.mpr hs)).2
    have p : (fun x => pairE τ s x b) = fun x => reducedEnergy τ (-s) x (-b) := by
      ext x
      unfold pairE reducedEnergy
      ring
    have q : (fun x => pairE τ s a x) = fun x => reducedEnergy τ (-s) (-a) x := by
      ext x
      unfold pairE reducedEnergy
      ring
    rw [p, q]
    exact ⟨L.congr_deriv (by ring), R.congr_deriv (by ring)⟩

theorem solution : Audit.A10265.claim_15 ↔ Audit.A10265s15.claim_1 := by
  constructor
  · intro h τ s a b hτ _
    have g : flow2 τ s a b (b * (s-a*b)/τ) (a * (s-a*b)/τ) := by
      unfold flow2
      constructor <;> field_simp
    simpa only [translateE] using (h τ s a b _ _ hτ).mp g
  · intro h τ s a b da db hτ
    obtain ⟨L,R⟩ := translate_deriv h τ s a b hτ
    have form : ∀ d z : ℝ, τ * d = z ↔ d = z / τ := by
      intro d z
      rw [eq_div_iff hτ.ne', mul_comm d τ]
    unfold flow2
    rw [form, form]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨L,R⟩
    · rintro ⟨ha,hb⟩
      exact ⟨neg_injective (ha.unique L), neg_injective (hb.unique R)⟩

end Sub.S10265s15
