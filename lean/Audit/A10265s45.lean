import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s45

def claim_1 : Prop :=
  ∀ (tau s : ℝ),
    0 < tau →
    0 < s →
    (∀ c0 theta : ℝ,
      0 < c0 →
      let a1 := Real.sqrt c0 * Real.cosh (theta / 2)
      let b1 := Real.sqrt c0 * Real.sinh (theta / 2)
      let a2 := Real.sqrt c0 * Real.sinh (theta / 2)
      let b2 := Real.sqrt c0 * Real.cosh (theta / 2)
      a1 ^ 2 - b1 ^ 2 = c0 ∧ a1 + b1 > 0 ∧
      a2 ^ 2 - b2 ^ 2 = -c0 ∧ a2 + b2 > 0) ∧
    (∀ a b : ℝ,
      a + b > 0 →
      a ^ 2 ≠ b ^ 2 →
      ∃ c0 theta : ℝ,
        0 < c0 ∧
        ((a ^ 2 > b ^ 2 ∧
          a = Real.sqrt c0 * Real.cosh (theta / 2) ∧
          b = Real.sqrt c0 * Real.sinh (theta / 2)) ∨
         (a ^ 2 < b ^ 2 ∧
          a = Real.sqrt c0 * Real.sinh (theta / 2) ∧
          b = Real.sqrt c0 * Real.cosh (theta / 2)))) ∧
    (∀ (a b : ℝ → ℝ),
      (∀ t : ℝ,
        HasDerivAt (fun t' => tau * a t') (b t * (s - a t * b t)) t ∧
        HasDerivAt (fun t' => tau * b t') (a t * (s - a t * b t)) t) →
      (∀ t : ℝ, a t ^ 2 - b t ^ 2 = a 0 ^ 2 - b 0 ^ 2) ∧
      ((a 0 + b 0 > 0) ↔
        ∃ aStar bStar : ℝ,
          aStar * bStar = s ∧ 0 < aStar ∧ 0 < bStar ∧
          Filter.Tendsto a Filter.atTop (nhds aStar) ∧
          Filter.Tendsto b Filter.atTop (nhds bStar)) ∧
      ((a 0 + b 0 < 0) ↔
        ∃ aStar bStar : ℝ,
          aStar * bStar = s ∧ aStar < 0 ∧ bStar < 0 ∧
          Filter.Tendsto a Filter.atTop (nhds aStar) ∧
          Filter.Tendsto b Filter.atTop (nhds bStar)))

end Audit.A10265s45
