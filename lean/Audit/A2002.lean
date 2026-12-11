import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2002

def inDisk (x y : ℝ) : Prop := x^2+y^2 ≤ 1

def claim_1 : Prop := ∀ z : ℝ,
  (∃ δ : ℝ, 0 < δ ∧ ∀ x, |x-z| < δ → ∃ y, inDisk x y) →
  ∃ a b : ℝ, a ≠ b ∧ ∀ y, inDisk z y → y=a ∨ y=b

def claim_2 : Prop := ∀ x₁ y₁ x₂ y₂ t : ℝ,
  inDisk x₁ y₁ → inDisk x₂ y₂ → (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → 0<t → t<1 →
  ((1-t)*x₁+t*x₂)^2 + ((1-t)*y₁+t*y₂)^2 < 1

end Audit.A2002
