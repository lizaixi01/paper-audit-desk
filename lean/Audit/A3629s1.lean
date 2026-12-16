import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s1

def krIrred {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ S : Finset ι, S ≠ ∅ → S ≠ Finset.univ → ∃ i ∈ S, ∃ j, j ∉ S ∧ A i j ≠ 0

def krIsLoopy {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  ∃ A : Matrix ι ι ℝ,
    (∀ i j, A i j = A j i) ∧
    (∀ i j, 0 ≤ A i j) ∧
    krIrred A ∧
    ∀ i j, Q i j = if i = j then ∑ k, A i k else -A i j

def krIsStrictlyLoopy {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  ∃ A : Matrix ι ι ℝ,
    (∀ i j, A i j = A j i) ∧
    (∀ i j, 0 ≤ A i j) ∧
    krIrred A ∧
    (∀ i j, Q i j = if i = j then ∑ k, A i k else -A i j) ∧
    ∃ i, 0 < A i i

def krIsLoopLess {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  ∃ A : Matrix ι ι ℝ,
    (∀ i j, A i j = A j i) ∧
    (∀ i j, 0 ≤ A i j) ∧
    krIrred A ∧
    (∀ i j, Q i j = if i = j then ∑ k, A i k else -A i j) ∧
    ∀ i, A i i = 0

def krLoopLessOfAdj {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then (∑ k, A i k) - A i i else -A i j

def krSubBB {n : ℕ} (α : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix ↥α ↥α ℝ :=
  fun i j => Q i.1 j.1

def krSubII {n : ℕ} (α : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix ↥αᶜ ↥αᶜ ℝ :=
  fun i j => Q i.1 j.1

def krSubBI {n : ℕ} (α : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix ↥α ↥αᶜ ℝ :=
  fun i j => Q i.1 j.1

def krSubIB {n : ℕ} (α : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix ↥αᶜ ↥α ℝ :=
  fun i j => Q i.1 j.1

noncomputable def krSchur {n : ℕ} (α : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix ↥α ↥α ℝ :=
  krSubBB α Q - krSubBI α Q * (krSubII α Q)⁻¹ * krSubIB α Q

noncomputable def krQac {n : ℕ} (α : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix ↥α ↥αᶜ ℝ :=
  -(krSubBI α Q * (krSubII α Q)⁻¹)

noncomputable def krLac {n : ℕ} (α : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix ↥α ↥αᶜ ℝ :=
  -(krSubBI α (krLoopLessOfAdj A) * (krSubII α (krLoopLessOfAdj A))⁻¹)

def krIsNonneg {ι κ : Type} (M : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

def krIsPositive {ι κ : Type} (M : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 < M i j

def krIsColumnStochastic {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) : Prop :=
  ∀ j, ∑ i, M i j = 1

def krInteriorConnected {n : ℕ} (α : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ S : Finset ↥αᶜ, S ≠ ∅ → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j : ↥αᶜ, j ∉ S ∧ Q i.1 j.1 ≠ 0

def krEachBoundaryAdjacentInterior {n : ℕ} (α : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : ↥α, ∃ j : ↥αᶜ, Q i.1 j.1 ≠ 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)),
    α ⊂ Finset.univ →
    2 ≤ α.card →
    (∀ i j, Q i j = Q j i) →
    krIsLoopy Q →
    (IsUnit (krSubII α Q)) ∧
    ((krIsLoopy Q → krIsLoopy (krSchur α Q)) ∧
      (krIsStrictlyLoopy Q → krIsStrictlyLoopy (krSchur α Q)) ∧
      (krIsLoopLess Q → krIsLoopLess (krSchur α Q)) ∧
      (∀ i j, (krSchur α Q) i j = (krSchur α Q) j i)) ∧
    (krIsNonneg (krQac α Q) ∧
      ((krInteriorConnected α Q ∧ krEachBoundaryAdjacentInterior α Q) →
        krIsPositive (krQac α Q)) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, A i j = A j i) →
        (∀ i j, 0 ≤ A i j) →
        krIrred A →
        (∀ i, A i i = 0) →
        (∀ i j, Q i j = if i = j then ∑ k, A i k else -A i j) →
        krQac α Q = krLac α A ∧ krIsColumnStochastic (krQac α Q)))

end Audit.A3629s1
