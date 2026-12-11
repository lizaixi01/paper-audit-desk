import Mathlib

set_option autoImplicit false

namespace Audit.A1688s1

def eulerFirstNeg (n k : ℕ) (lam : ℚ) : ℚ :=
  (1 / 2) ^ k * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) * lam ^ j * (j : ℚ) ^ n
def claim_1 : Prop :=
  eulerFirstNeg 0 0 1 = 0 ∧ eulerFirstNeg 0 1 1 = 1 / 2 ∧ eulerFirstNeg 0 2 1 = 3 / 4 ∧ eulerFirstNeg 0 3 1 = 7 / 8 ∧ eulerFirstNeg 0 4 1 = 15 / 16 ∧ eulerFirstNeg 0 5 1 = 33 / 32 ∧ eulerFirstNeg 0 6 1 = 33 / 64 ∧ eulerFirstNeg 0 7 1 = 81 / 64

end Audit.A1688s1
