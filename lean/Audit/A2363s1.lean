import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2363s1

noncomputable def starHalfMatrix (k : ℕ) : Matrix (Fin (3 * k ^ 2 + 2)) (Fin (3 * k ^ 2 + 2)) ℝ :=
  fun i j =>
    if i = j then
      if i = 0 then (3 * k ^ 2 + 1 : ℕ) else 1
    else if i = 0 ∨ j = 0 then 1 / 2 else 0

noncomputable def eigenvalueSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧ M.mulVec x = r • x}

noncomputable def largestEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (eigenvalueSet M)

noncomputable def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    largestEigenvalue (starHalfMatrix k) =
      ((3 * k ^ 2 + 1 : ℕ) : ℝ) / 2

end Audit.A2363s1
