import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1725s1

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p q : ℕ), (2 * (q : ℤ) ≤ (p : ℤ) * ((p : ℤ) - 1)) →
    ∃ f : ℝ → ℝ,
      (∀ x : ℝ, 0 ≤ x → x ≤ (p : ℝ) - 1 →
        0 ≤ f x - (x - 1) / 2 ∧
        (f x - (x - 1) / 2) ^ 2 = 2 * (q : ℝ) - (p : ℝ) * x + (1 + x) ^ 2 / 4) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (p : ℝ) - 1 → f y ≤ f x)

end Audit.A1725s1
