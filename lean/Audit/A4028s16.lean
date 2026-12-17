import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4028s16

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : Fin m → Fin n → ℝ),
    (∀ i : Fin m, ∀ j : Fin n, 0 < lam i j) →
    let alpha : Fin m → ℝ := fun i => ∑ j : Fin n, lam i j
    let beta : Fin n → ℝ := fun j => ∑ i : Fin m, lam i j
    let numer : ℝ :=
      (∏ i : Fin m, (alpha i) ^ (alpha i)) * ∏ j : Fin n, (beta j) ^ (beta j)
    let denom : ℝ :=
      (∏ i : Fin m, ∏ j : Fin n, (lam i j) ^ (lam i j)) ^ 2
    1 < numer / denom

end Audit.A4028s16
