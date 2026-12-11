import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2389

noncomputable def remainderLower (t : ℝ) := 1+t/2-t^2/8
noncomputable def derivativeNumerator (t θ : ℝ) := ((3-θ)*t+2)*t^2

def claim_1 : Prop :=
  ∀ t : ℝ, |t| ≤ 1/10 → remainderLower t ≤ Real.sqrt (1+t)

def claim_2 : Prop :=
  ∀ t theta : ℝ, |t| ≤ 1/10 → 0 < theta → theta < 1 →
    0 < derivativeNumerator t theta / (16 * (Real.sqrt (1+theta*t))^5)

end Audit.A2389
