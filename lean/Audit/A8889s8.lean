import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s8

def claim_1 : Prop :=
  ∀ (n k : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (lamA lamB lamAdd : ℕ → ℝ),
    2 ≤ k → k < n →
    Matrix.IsHermitian A → Matrix.IsHermitian B →
    (∀ i, i < n → ∃ x : Fin n → ℝ, x ≠ 0 ∧ A.mulVec x = lamA i • x) →
    (∀ i, i < n → ∃ x : Fin n → ℝ, x ≠ 0 ∧ B.mulVec x = lamB i • x) →
    (∀ i, i < n → ∃ x : Fin n → ℝ, x ≠ 0 ∧ (A + B).mulVec x = lamAdd i • x) →
    (∀ i j, i < n → j < n → i ≤ j → lamA j ≤ lamA i) →
    (∀ i j, i < n → j < n → i ≤ j → lamB j ≤ lamB i) →
    (∀ i j, i < n → j < n → i ≤ j → lamAdd j ≤ lamAdd i) →
    (∀ s, 2 ≤ s → s ≤ k → lamA s + lamB n = lamAdd s) →
    ∃ x : Fin (k - 1) → Fin n → ℝ,
      (∀ i, x i ≠ 0) ∧
      (∀ i j, i ≠ j → ∑ v : Fin n, x i v * x j v = 0) ∧
      ∀ i,
        A.mulVec (x i) = lamA (i.val + 2) • x i ∧
        B.mulVec (x i) = lamB n • x i ∧
        (A + B).mulVec (x i) = lamAdd (i.val + 2) • x i

end Audit.A8889s8
