import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s7

def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian),
    let hC : (A + B).IsHermitian := hA.add hB
    let toIndex : Fin n → Fin (Fintype.card (Fin n)) := fun i => Fin.cast (by simp) i
    let upperIndex : ∀ (i j : Fin n), j ≤ i → Fin n := fun i j _ => ⟨i.val - j.val, by omega⟩
    let lowerIndex : ∀ (i j : Fin n), i ≤ j → Fin n := fun i j _ => ⟨n + i.val - j.val - 1, by omega⟩
    let eigA : Fin n → ℝ := fun i => hA.eigenvalues₀ (toIndex i)
    let eigB : Fin n → ℝ := fun i => hB.eigenvalues₀ (toIndex i)
    let eigC : Fin n → ℝ := fun i => hC.eigenvalues₀ (toIndex i)
    let shared : ℝ → ℝ → ℝ → Prop := fun a b c => ∃ x : Fin n → ℂ, x ≠ 0 ∧
      Matrix.mulVec A x = (a : ℂ) • x ∧ Matrix.mulVec B x = (b : ℂ) • x ∧
      Matrix.mulVec (A + B) x = (c : ℂ) • x
    (∀ (i j : Fin n) (hji : j ≤ i),
      let lhs := eigC i
      let rhs := eigA j + eigB (upperIndex i j hji)
      lhs ≤ rhs ∧ (lhs = rhs ↔ shared (eigA j) (eigB (upperIndex i j hji)) lhs)) ∧
    (∀ (i j : Fin n) (hij : i ≤ j),
      let lhs := eigC i
      let rhs := eigA j + eigB (lowerIndex i j hij)
      lhs ≥ rhs ∧ (lhs = rhs ↔ shared (eigA j) (eigB (lowerIndex i j hij)) lhs))

end Audit.A8889s7
