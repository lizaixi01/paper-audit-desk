import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9478s1

noncomputable def pNorm (n : ℕ) (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.rpow (∑ i : Fin n, Real.rpow |x i| p) (1 / p)

def claim_1 : Prop :=
  ∀ (n : ℕ) (p : ℝ) (x y : Fin n → ℝ),
    1 < p →
    (∀ i, 0 ≤ x i) →
    (∀ i, 0 ≤ y i) →
    pNorm n p (x + y) ≤ pNorm n p x + pNorm n p y ∧
    (x ≠ 0 → y ≠ 0 →
      (pNorm n p (x + y) = pNorm n p x + pNorm n p y ↔
        ∃ α : ℝ, 0 < α ∧ x = α • y))

end Audit.A9478s1
