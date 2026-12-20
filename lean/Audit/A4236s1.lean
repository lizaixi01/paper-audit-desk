import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4236s1

-- The three intensities yield one stationary point in each intervening interval.
def claim_1 : Prop :=
  ∀ (input : ℝ → ℝ) (a b c : ℝ), a < b → b < c →
    Differentiable ℝ input → input a = input b → input b = input c →
    ∃ u v : ℝ, a < u ∧ u < b ∧ b < v ∧ v < c ∧
      deriv input u = 0 ∧ deriv input v = 0

end Audit.A4236s1
