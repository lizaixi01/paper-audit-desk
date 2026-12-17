import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5875

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      (¬ ∃ x : Fin n → ℝ, (A.mulVec x) = b) ↔
        ∃ y : Fin m → ℝ,
          (∀ j : Fin n, (∑ i : Fin m, y i * A i j) = 0) ∧
          ((∑ i : Fin m, y i * b i) ≠ 0)

def claim_2 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      (∃ x : Fin n → ℝ, (∀ i : Fin m, (A.mulVec x) i ≤ b i) ∧ (∀ j : Fin n, 0 ≤ x j)) →
      (∃ y : Fin m → ℝ, (∀ j : Fin n, c j ≤ ((Matrix.transpose A).mulVec y) j) ∧ (∀ i : Fin m, 0 ≤ y i)) →
        ∃ x : Fin n → ℝ, ∃ y : Fin m → ℝ,
          (∀ i : Fin m, (A.mulVec x) i ≤ b i) ∧ (∀ j : Fin n, 0 ≤ x j) ∧
          (∀ j : Fin n, c j ≤ ((Matrix.transpose A).mulVec y) j) ∧ (∀ i : Fin m, 0 ≤ y i) ∧
          ((∑ j : Fin n, c j * x j) = (∑ i : Fin m, y i * b i))

def claim_3 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (v : ℝ) (y : Fin m → ℝ) (u : ℝ),
      ((∀ j : Fin n, 0 ≤ x j) ∧ (∑ j : Fin n, x j = 1) ∧
        (∀ i : Fin m, (A.mulVec x) i ≤ v) ∧
        (∀ (x' : Fin n → ℝ) (v' : ℝ), (∀ j : Fin n, 0 ≤ x' j) → (∑ j : Fin n, x' j = 1) →
          (∀ i : Fin m, (A.mulVec x') i ≤ v') → v ≤ v')) →
      ((∀ i : Fin m, 0 ≤ y i) ∧ (∑ i : Fin m, y i = 1) ∧
        (∀ j : Fin n, u ≤ ((Matrix.transpose A).mulVec y) j) ∧
        (∀ (y' : Fin m → ℝ) (u' : ℝ), (∀ i : Fin m, 0 ≤ y' i) → (∑ i : Fin m, y' i = 1) →
          (∀ j : Fin n, u' ≤ ((Matrix.transpose A).mulVec y') j) → u' ≤ u)) →
        u = v

def claim_4 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℝ),
      (¬ ∃ y : Fin m → ℝ,
          (∀ j : Fin n, 0 ≤ (∑ i : Fin m, y i * A i j)) ∧
          (∃ j : Fin n, (∑ i : Fin m, y i * A i j) ≠ 0)) ↔
        ∃ x : Fin n → ℝ, (A.mulVec x) = 0 ∧ (∀ j : Fin n, 0 < x j)

def claim_5 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A B : Matrix (Fin m) (Fin n) ℝ), (∀ i : Fin m, ∀ j : Fin n, 0 < B i j) →
      ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (v : ℝ),
        (∀ j : Fin n, 0 ≤ x j) ∧ (∑ j : Fin n, x j = 1) ∧
        (∀ i : Fin m, 0 ≤ y i) ∧ (∑ i : Fin m, y i = 1) ∧
        (∀ i : Fin m, (A.mulVec x) i ≤ ((B.mulVec x) i) * v) ∧
        (∀ j : Fin n, v * (∑ i : Fin m, y i * B i j) ≤ (∑ i : Fin m, y i * A i j))

def claim_6 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      (∃ x : Fin n → ℝ, (∀ i : Fin m, (A.mulVec x) i ≤ b i) ∧ (∀ j : Fin n, 0 ≤ x j)) →
      (∃ y : Fin m → ℝ, (∀ j : Fin n, c j ≤ ((Matrix.transpose A).mulVec y) j) ∧ (∀ i : Fin m, 0 ≤ y i)) →
        ∃ x : Fin n → ℝ, ∃ y : Fin m → ℝ,
          (∀ i : Fin m, (A.mulVec x) i ≤ b i) ∧ (∀ j : Fin n, 0 ≤ x j) ∧
          (∀ j : Fin n, c j ≤ ((Matrix.transpose A).mulVec y) j) ∧ (∀ i : Fin m, 0 ≤ y i) ∧
          ((∑ j : Fin n, c j * x j) = (∑ i : Fin m, y i * b i)) ∧
          ((∑ i : Fin m, y i * (b i - (A.mulVec x) i)) = 0) ∧
          ((∑ j : Fin n, (((Matrix.transpose A).mulVec y) j - c j) * x j) = 0) ∧
          (∀ i : Fin m, 0 < y i + (b i - (A.mulVec x) i)) ∧
          (∀ j : Fin n, 0 < x j + (((Matrix.transpose A).mulVec y) j - c j))

end Audit.A5875
