import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s33

noncomputable def phi (k i : ℕ) (c : ℝ) : ℝ :=
  ((k.choose (i + 1)) : ℝ) *
    ((i : ℝ) ^ (i + 1) *
      (c * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1)) /
    (c * ((k : ℝ) - 1)) ^ k

def claim_1 : Prop :=
  ∀ (k i : ℕ), 2 ≤ i → i < k →
    phi k i (833 / 500) =
      ((k.choose (i + 1)) : ℝ) *
        ((i : ℝ) ^ (i + 1) *
          ((833 / 500) * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1)) /
        ((833 / 500) * ((k : ℝ) - 1)) ^ k ∧
    ((k.choose (i + 1)) : ℝ) *
          ((i : ℝ) ^ (i + 1) *
            ((833 / 500) * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1)) /
          ((833 / 500) * ((k : ℝ) - 1)) ^ k ≤
        ((i : ℝ) ^ (i + 1) *
          Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1) /
            ((833 / 500) * ((k : ℝ) - 1))))) /
          (((i + 1).factorial : ℝ) * (833 / 500) ^ (i + 1)) ∧
    ((i : ℝ) ^ (i + 1) *
          Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1) /
            ((833 / 500) * ((k : ℝ) - 1))))) /
          (((i + 1).factorial : ℝ) * (833 / 500) ^ (i + 1)) ≤
        (Real.exp (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * (833 / 500))) /
          (833 / 500)) ^ (i + 1)

end Audit.A3526s33
