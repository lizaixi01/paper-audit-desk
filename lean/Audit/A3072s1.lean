import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3072s1

def claim_1 : Prop :=
  ∀ (α : ℝ),
  (∃ (a b : ℕ → ℚ) (d : ℕ → ℕ) (D ε : ℝ),
    0 < ε ∧ ε < 1 ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < |(a n : ℝ) * α - (b n : ℝ)| ∧ |(a n : ℝ) * α - (b n : ℝ)| < ε ^ n) ∧
    (∀ n : ℕ, ∃ k : ℤ, (d n : ℚ) * a n = ↑k) ∧
    (∀ n : ℕ, ∃ k : ℤ, (d n : ℚ) * b n = ↑k) ∧
    (∀ n : ℕ, (d n : ℝ) < D ^ n) ∧
    D * ε < 1) →
  Irrational α

end Audit.A3072s1
