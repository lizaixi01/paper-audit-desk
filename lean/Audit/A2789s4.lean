import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2789s4

def claim_1 : Prop :=
  let P : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 + 1) * p.2 ≥ 1}
  let val_fra : ℝ → ℝ → ℝ := fun a b =>
    sInf {t | ∃ p ∈ P, t = a * p.1 + b * p.2}
  let A : ℝ → ℝ → ℝ := fun a b => a + b
  let golden : ℝ := (-1 + Real.sqrt 5) / 2
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → val_fra a b = 2 * Real.sqrt (a * b) - a) ∧
  (sSup {r | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ r = val_fra a b / A a b} = golden) ∧
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a ≠ 0 ∨ b ≠ 0) →
    (val_fra a b / A a b = golden ↔
      ∃ q : ℝ, 0 < q ∧ a = q * (1 - golden) ∧ b = q)) ∧
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a ≠ 0 ∨ b ≠ 0) →
    (∃ t : ℝ, 0 < t ∧ ∃ r s : ℚ, a = t * r ∧ b = t * s) →
    val_fra a b / A a b ≠ golden)

end Audit.A2789s4
