import Mathlib
import Audit.A10265
import Audit.A10265s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s46

open Audit.A10265 Audit.A10265s46

theorem chart_iff {a b c z : ℝ} :
    hyperbolic_coordinates a b c z ↔ 0 < c ∧ chart c z a b := by
  have diff (hc : 0 ≤ c) :
      bigCoord c z ^ 2 - smallCoord c z ^ 2 = c := by
    unfold bigCoord smallCoord
    rw [mul_pow, mul_pow, Real.sq_sqrt hc, ← mul_sub, Real.cosh_sq_sub_sinh_sq, mul_one]
  constructor
  · rintro ⟨hc,(⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩)⟩
    · refine ⟨?_,Or.inl ⟨rfl,rfl⟩⟩
      rw [← diff hc]
      exact sub_pos.mpr h
    · refine ⟨?_,Or.inr ⟨rfl,rfl⟩⟩
      have hp := sub_pos.mpr h
      exact (diff hc) ▸ (show 0 < bigCoord c z ^ 2 - smallCoord c z ^ 2 from hp)
  · rintro ⟨hc,h⟩
    have lt : smallCoord c z ^ 2 < bigCoord c z ^ 2 := sub_pos.mp ((diff hc.le).symm ▸ hc)
    refine ⟨hc.le,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨lt,rfl,rfl⟩
    · exact Or.inr ⟨lt,rfl,rfl⟩

theorem solution : Audit.A10265.claim_46 ↔ Audit.A10265s46.claim_1 := by
  constructor
  · intro h a b c z hab
    exact h c z a b (chart_iff.mp hab).1 (chart_iff.mp hab).2
  · intro h c z a b hc hab
    exact h a b c z (chart_iff.mpr ⟨hc,hab⟩)

end Sub.S10265s46
