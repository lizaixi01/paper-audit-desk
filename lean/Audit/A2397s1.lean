import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2397s1

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ δ : WithTop ℕ → WithTop ℕ → ℝ,
    (∀ x y, x ≤ y → δ x y = 0) ∧
    (∀ (x : WithTop ℕ) (j : ℕ), (j : WithTop ℕ) < x → (j : ℝ) * δ x j = 1) ∧
    (∀ x y, 0 ≤ δ x y) ∧
    (∀ x y, δ x y = 0 → δ y x = 0 → x = y) ∧
    (∀ x y z, δ x z ≤ δ x y + δ y z)

end Audit.A2397s1
