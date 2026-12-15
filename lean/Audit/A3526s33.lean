import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s33

noncomputable def phi (k i : ℕ) (c : ℝ) : ℝ :=
  (Nat.choose k (i + 1) : ℝ) *
    (i : ℝ) ^ (i + 1) *
      (c * (k - 1 : ℕ) - (i + 1 : ℕ)) ^ (k - i - 1 : ℕ) /
    (c * (k - 1 : ℕ)) ^ k

def claim_1 : Prop :=
  ∀ (k i : ℕ) (c : ℝ),
    2 ≤ i →
    i + 1 ≤ k →
    1 < c →
    c * (k - 1 : ℕ) > (i + 1 : ℕ) →
    phi k i c ≤
      (i : ℝ) ^ (i + 1) *
          Real.exp (-((i + 1 : ℕ) : ℝ) * ((k - i - 1 : ℕ) : ℝ) /
            (c * (k - 1 : ℕ))) /
        ((i + 1).factorial : ℝ) / c ^ (i + 1) ∧
      phi k i c ≤
        (Real.exp (1 - ((k - i : ℕ) : ℝ) / ((k : ℝ) * c)) / c) ^ (i + 1)

end Audit.A3526s33
