import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1764

def binomialValue (x : ℚ) : Nat → ℚ
  | 0 => 1
  | j+1 => binomialValue x j * (x - (j : ℚ)) / ((j : ℚ)+1)

def pPolynomial (m : ℚ) (d j : Nat) : ℚ :=
  binomialValue (m+(j : ℚ)-1) (j-1) *
    binomialValue (m+((d-j : Nat) : ℚ)-1) (d-j)

def claim_1 : Prop :=
  ∀ (m : ℚ) (d j : Nat), 1 ≤ j → 2*j ≤ d →
    pPolynomial m d (d-j) = ((d : ℚ)/(j : ℚ)-1) * pPolynomial m d j

end Audit.A1764
