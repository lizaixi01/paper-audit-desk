import Mathlib

set_option autoImplicit false

namespace Audit.A2192s14

noncomputable def spectralRadius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℝ, ∃ x : Fin n → ℝ, x ≠ 0 ∧ Matrix.mulVec M x = μ • x ∧ r = |μ|}

def pathAdjMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0)

def pathDegMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ((Finset.univ.filter (fun j : Fin n => i.val + 1 = j.val ∨ j.val + 1 = i.val)).card : ℝ))

def AalphaMat (α : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  α • pathDegMat n + (1 - α) • pathAdjMat n

def claim_1 : Prop :=
  ∀ (n : ℕ) (α : ℝ), 0 ≤ α → α ≤ 1 →
    ((0 ≤ α ∧ α < 1 / 2 →
      spectralRadius (AalphaMat α n) ≤ 2 * α + 2 * (1 - α) * Real.cos (Real.pi / ((n : ℝ) + 1)) ∧
      (spectralRadius (AalphaMat α n) = 2 * α + 2 * (1 - α) * Real.cos (Real.pi / ((n : ℝ) + 1)) ↔
        α = 0 ∨ α = 1 / 2 ∨ α = 1)) ∧
    ((1 / 2 ≤ α ∧ α ≤ 1) →
      spectralRadius (AalphaMat α n) ≤ 2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ)) ∧
      (spectralRadius (AalphaMat α n) = 2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ)) ↔
        α = 0 ∨ α = 1 / 2 ∨ α = 1)))

end Audit.A2192s14
