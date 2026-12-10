import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Audit.A1886

def weightLP (a b : List ℚ) (Gamma : ℚ) : Prop :=
  a.length = 8 ∧ b.length = 8 ∧
  a[0]!+b[0]! ≤ 1/2 ∧ (1/16 : ℚ)/2 ≤ a[0]! ∧ Gamma ≤ a.sum ∧
  ∀ k : Nat, k < 8 →
    0 ≤ a[k]! ∧ 0 ≤ b[k]! ∧
    (a.drop k).sum + (3/2)*b[k]! ≤ (1/2)^k*(15/16)^(k-1) ∧
    (1 ≤ k → a[k]!+b[k]! ≤ (1/2)^(k+1)*(15/16)^(k-1)*(17/16)) ∧
    Gamma ≤ (a.take k).sum + 2*b[k]! ∧
    Gamma ≤ (a.take (k+1)).sum + (3/2)*b[k]!

def claim_1 : Prop :=
  ∃ (a b : List ℚ) (Gamma : ℚ), 505/1000 < Gamma ∧ weightLP a b Gamma

end Audit.A1886
