import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2223

def printedPoly (t : ℤ) := t^5-5*t^3+5*t+2

def claim_1 : Prop := printedPoly 2=0

def claim_2 : Prop := ∀ t : ℤ, printedPoly t=(t+2)*(t^2-t-1)^2

theorem refute_claim_1 : ¬ claim_1 := by norm_num [claim_1,printedPoly]

theorem prove_claim_2 : claim_2 := by
  intro t
  unfold printedPoly
  ring

end Audit.A2223
