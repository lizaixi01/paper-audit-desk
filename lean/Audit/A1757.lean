import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1757

noncomputable def expandedGain (p x : ℝ) : ℝ :=
  Real.sqrt 2/4*p^2 + (1-Real.sqrt 2/2)*p +
    (1-p)*(Real.sqrt 2/2)*(1-x) + Real.sqrt 2/4*x^2 + (1-Real.sqrt 2/2)*x

def claim_1 : Prop :=
  ∀ p x : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ x → x ≤ 1 →
    expandedGain p x = (Real.sqrt 2/4)*(p+x-(2-Real.sqrt 2))^2 + (2-Real.sqrt 2) ∧
      2-Real.sqrt 2 ≤ expandedGain p x

end Audit.A1757
