import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s9

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ), 0 < d →
      let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => -(∑ i : Fin d, x i ^ 4)
      let c : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (∑ i : Fin d, x i ^ 2) - 1
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
        |f x| ≤ 1 ∧
        ∀ p : ℕ, 1 ≤ p → p ≤ 3 →
          ‖iteratedFDeriv ℝ p f x‖ ≤ C * Real.sqrt (d : ℝ) ∧
          ‖iteratedFDeriv ℝ p c x‖ ≤ 2

end Audit.A10905s9
