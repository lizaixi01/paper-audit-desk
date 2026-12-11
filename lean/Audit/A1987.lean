import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1987

noncomputable def remainderLower (t : ℝ) := 1+t/2-t^2/8
noncomputable def derivativeNumerator (t θ : ℝ) := ((3-θ)*t+2)*t^2

def claim_1 : Prop := ∀ t : ℝ, -1 < t → remainderLower t ≤ Real.sqrt (1+t)
def claim_2 : Prop := ∀ t θ : ℝ, -1 < t → 0 < θ → θ < 1 → t ≠ 0 →
  0 < derivativeNumerator t θ

end Audit.A1987
