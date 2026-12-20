import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s10

def claim_1 : Prop := by
  classical
  exact ∀ (n : ℕ), 2 ≤ n → ∀ (α : ℝ), (1 / 2 : ℝ) < α → α < 1 →
    let side : Fin n → Bool := fun v => decide (v.val < (n + 1) / 2)
    let adj : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ side u ≠ side v
    ∀ (x y : Fin n), adj x y →
      let adjDel : Fin n → Fin n → Prop := fun u v =>
        adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
      let aMatrix : Matrix (Fin n) (Fin n) ℝ := fun u v =>
        if u = v then α * (↑((Finset.univ.filter fun w => adj u w).card) : ℝ)
        else if adj u v then 1 - α else 0
      let delMatrix : Matrix (Fin n) (Fin n) ℝ := fun u v =>
        if u = v then α * (↑((Finset.univ.filter fun w => adjDel u w).card) : ℝ)
        else if adjDel u v then 1 - α else 0
      sInf (spectrum ℝ delMatrix) < sInf (spectrum ℝ aMatrix)

end Audit.A8889s10
