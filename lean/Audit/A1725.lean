import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1725

noncomputable def packingRadicand (p q : Nat) (x : ℝ) : ℝ :=
  2 * (q : ℝ) - (p : ℝ) * x + (1 + x)^2 / 4

def claim_1 : Prop :=
  ∀ p q : Nat, (2 * (q : ℤ) ≤ (p : ℤ) * ((p : ℤ) - 1)) →
    ∃ f : ℝ → ℝ,
      (∀ x : ℝ, 0 ≤ x → x ≤ (p : ℝ) - 1 →
        ∃ y : ℝ, 0 ≤ y ∧ y^2 = packingRadicand p q x ∧ f x = (x - 1) / 2 + y) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (p : ℝ) - 1 → f y ≤ f x)

end Audit.A1725
