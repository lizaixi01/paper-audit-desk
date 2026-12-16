import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2363s1

noncomputable def starAdjMatrix (k : ℕ) :
    Matrix (Fin (3 * k ^ 2 + 2)) (Fin (3 * k ^ 2 + 2)) ℝ :=
  fun i j => if i ≠ j ∧ (i = 0 ∨ j = 0) then 1 else 0

noncomputable def starDegMatrix (k : ℕ) :
    Matrix (Fin (3 * k ^ 2 + 2)) (Fin (3 * k ^ 2 + 2)) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then 3 * (k : ℝ) ^ 2 + 1 else 1)

noncomputable def AalphaStar (k : ℕ) (α : ℝ) :
    Matrix (Fin (3 * k ^ 2 + 2)) (Fin (3 * k ^ 2 + 2)) ℝ :=
  α • starDegMatrix k + (1 - α) • starAdjMatrix k

noncomputable def largestEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ M.mulVec x = μ • x}

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    largestEigenvalue (AalphaStar k (1 / 2)) = (3 * (k : ℝ) ^ 2 + 1) / 2

end Audit.A2363s1
