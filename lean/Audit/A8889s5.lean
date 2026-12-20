import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s5

def claim_1 : Prop :=
  ∀ (n s : ℕ) (α : ℝ), 1 ≤ s → s < n → 0 ≤ α → α ≤ 1 →
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      if i = j then
        α * (if i.val < s then ((n - 1 : ℕ) : ℝ) else (s : ℝ))
      else if i.val < s ∨ j.val < s then 1 - α else 0
    Matrix.charpoly M =
      (Polynomial.X - Polynomial.C ((n : ℝ) * α - 1)) ^ (s - 1) *
      (Polynomial.X - Polynomial.C ((s : ℝ) * α)) ^ (n - s - 1) *
      (Polynomial.X ^ 2 -
        Polynomial.C ((n : ℝ) * α + (s : ℝ) - 1) * Polynomial.X +
        Polynomial.C ((s : ℝ) * α * ((s : ℝ) - 1) -
          (s : ℝ) * ((n - s : ℕ) : ℝ) * (1 - 2 * α)))

end Audit.A8889s5
