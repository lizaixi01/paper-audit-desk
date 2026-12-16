import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s6

def dot3 {N : ℕ} (y x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, y i * x i

noncomputable def indH {N : ℕ} (x y : Fin N → ZMod 3) : ℝ :=
  if dot3 y x = 1 then 1 else 0

noncomputable def paperExpr {N : ℕ} (x₁ x₂ x₃ x₄ : Fin N → ZMod 3) : ℝ :=
  ∑ y : Fin N → ZMod 3,
    (indH x₁ y - 1 / 3) * (indH x₂ y - 1 / 3) *
    (indH x₃ y - 1 / 3) * (indH x₄ y - 1 / 3)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x₁ x₂ x₃ x₄ : Fin N → ZMod 3),
    x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 → x₄ ≠ 0 →
    (|paperExpr x₁ x₂ x₃ x₄| ≤ C * (3 : ℝ) ^ N ∧
    ((¬ ∃ a b c d : ZMod 3,
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) ∧
      a • x₁ + b • x₂ + c • x₃ + d • x₄ = 0) →
      paperExpr x₁ x₂ x₃ x₄ = 0))

end Audit.A3490s6
