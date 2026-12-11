import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2003

def claim_1 : Prop := ∀ (B : ℝ) (a b : ℕ), 1 ≤ a → a ≤ b → (b.totient : ℝ) ≤ B →
  ∃ u v : ℕ, 1 ≤ u ∧ u ≤ v ∧ u.Coprime v ∧ (v.totient : ℝ) ≤ B ∧
    (u : ℚ)/v = (a : ℚ)/b

end Audit.A2003
