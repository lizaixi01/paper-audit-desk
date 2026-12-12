import Mathlib

set_option autoImplicit false

namespace Audit.A1688s2

def secondKindEulerNegOrder (n k : ℕ) : ℚ :=
  ((2 : ℚ) ^ k)⁻¹ * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) * (2 * (j : ℚ) - (k : ℚ)) ^ n

def claim_1 : Prop :=
  secondKindEulerNegOrder 0 0 = 1 ∧
  secondKindEulerNegOrder 0 1 = 0 ∧
  secondKindEulerNegOrder 0 2 = 1 ∧
  secondKindEulerNegOrder 0 3 = 0 ∧
  secondKindEulerNegOrder 0 4 = 1 ∧
  secondKindEulerNegOrder 0 5 = 0 ∧
  secondKindEulerNegOrder 0 6 = 1 ∧
  secondKindEulerNegOrder 0 7 = 0 ∧
  secondKindEulerNegOrder 0 8 = 1 ∧
  secondKindEulerNegOrder 0 9 = 0

end Audit.A1688s2
