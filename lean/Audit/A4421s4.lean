import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4421s4

def claim_1 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r →
    ((n : ℝ) / r) ^ r ≤ n.choose r ∧
    (n.choose r : ℝ) ≤ (n : ℝ) ^ r / r.factorial ∧
    (n : ℝ) ^ r / r.factorial ≤ (Real.exp 1 * n / r) ^ r

end Audit.A4421s4
