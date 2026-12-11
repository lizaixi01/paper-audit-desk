import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1984

noncomputable def reducedConstant : ℝ :=
  3+3*Real.sqrt 5+7*Real.sqrt 10-9*Real.sqrt 2

def claim_1 : Prop := |reducedConstant - (16116:ℝ)/1000| ≤ 1/2000

def printedEdgeTotal (n : Nat) : Nat := 1+4+3+2+1+1+(n-9)

def claim_2 : Prop := ∀ n : Nat, 9 ≤ n → printedEdgeTotal n = n+2

def claim_3 : Prop :=
  |reducedConstant - (19116:ℝ)/1000| ≤ 1/2000 ∧
    (∀ n : Nat, 9 ≤ n → 1+4+3+2+1+(n-9) = n+2)

end Audit.A1984
