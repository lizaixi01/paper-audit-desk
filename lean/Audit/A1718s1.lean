import Mathlib

set_option autoImplicit false

namespace Audit.A1718s1

def printedGammaMem (N : ℕ) (a b c d : ℤ) : Prop :=
  a * d - b * c = 1 ∧
    Int.ModEq (↑N) a 1 ∧
    Int.ModEq (↑N) d 1 ∧
    Int.ModEq (↑N) c 0 ∧
    Int.ModEq (↑N) d 0

def claim_1 : Prop :=
  ∀ (N : ℕ), 0 < N → printedGammaMem N 1 0 0 1

end Audit.A1718s1
