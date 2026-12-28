import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s5

def ExactlyOnePositiveEigenvalue2 (a b c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ y ≤ 0 ∧ x + y = a + c ∧ x * y = a * c - b ^ 2

def claim_1 : Prop :=
  ∀ a b c : ℝ,
    ExactlyOnePositiveEigenvalue2 a b c →
      b ^ 2 ≥ a * c

end Audit.A3515s5
