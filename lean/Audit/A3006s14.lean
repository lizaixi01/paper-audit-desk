import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s14

def turanTwoEdgeCount (n : ℕ) : ℕ :=
  (n / 2) * (n - n / 2)

def quarterSquareNatFloor (n : ℕ) : ℕ :=
  n ^ 2 / 4

def quarterSquareRat (n : ℕ) : ℚ :=
  ((n : ℚ) ^ 2) / 4

def claim_1 : Prop :=
  ∀ (k a b : ℕ),
    5 ≤ 2 * k + 1 →
    2 * k + 1 ≤ a →
    2 ≤ b →
      ((turanTwoEdgeCount a + turanTwoEdgeCount b : ℕ) : ℚ) ≤
          quarterSquareRat a + quarterSquareRat b ∧
        quarterSquareRat a + quarterSquareRat b <
          ((quarterSquareNatFloor (a + b - 1) : ℕ) : ℚ) ∧
        ((quarterSquareNatFloor (a + b - 1) : ℕ) : ℚ) =
          ((turanTwoEdgeCount (a + b - 1) : ℕ) : ℚ)

end Audit.A3006s14
