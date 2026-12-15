import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s32

noncomputable def c (n k : ℕ) : ℝ :=
  k - (k + 1 : ℝ) / (n * (k + 2 : ℝ))

noncomputable def claim_1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → k ≤ n - 2 →
    let ck : ℝ := c n k
    let Pck : ℝ := ck * (ck - (k - (k - 1 : ℝ) / (n - 1 : ℝ))) -
      (k - 1 : ℝ) ^ 2 / (n - 1 : ℝ)
    Pck = -(k : ℝ) * (k + 1 : ℝ) / (n * (k + 2 : ℝ)) +
        (1 / (n : ℝ) ^ 2) * ((k + 1 : ℝ) / (k + 2 : ℝ)) ^ 2 +
        (k - 1 : ℝ) / (n * (n - 1 : ℝ) * (k + 2 : ℝ)) +
        (k - 1 : ℝ) / n ∧
      Pck = -2 / (n * (k + 2 : ℝ)) +
        (1 / (n : ℝ) ^ 2) * ((k + 1 : ℝ) / (k + 2 : ℝ)) ^ 2 +
        (k - 1 : ℝ) / (n * (n - 1 : ℝ) * (k + 2 : ℝ))

end Audit.A3835s32
