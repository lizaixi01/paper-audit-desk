import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2004

noncomputable def printedBound : ℝ := 96 * 320 * 35 * 10^96 * Real.log (200*35*10)
noncomputable def precedingBound : ℝ := 320*35*10^96 * Real.log (200*35*10^96)

def claim_1 : Prop := ∀ N : ℝ, N-1 ≤ printedBound → N < 10^103
def claim_2 : Prop := ∀ N : ℝ, N-1 ≤ precedingBound → N < 10^103

end Audit.A2004
