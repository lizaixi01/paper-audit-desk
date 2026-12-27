import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s12

noncomputable def q_val (r : ℕ) : ℝ := 1 - 1 / (2 : ℝ) ^ r

def claim_1 : Prop :=
  ∀ (r k : ℕ) (b : ℝ),
    2 ≤ r →
    0 < b →
    Real.exp b * (q_val r) ^ k > 2 * b →
    (Real.exp b * (q_val r) ^ k / (1 + (q_val r) ^ k) > b) ∧
      (b > b / (-((2 : ℝ) ^ r) * Real.log (q_val r)))

end Audit.A3330s12
