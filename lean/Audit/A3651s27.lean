import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s27

open Finset

def larsStandardized (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, y i = 0) ∧
  (∀ j : Fin m, ∑ i : Fin n, X i j = 0) ∧
  (∀ j : Fin m, ∑ i : Fin n, (X i j) ^ 2 = 1) ∧
  LinearIndependent ℝ (fun j : Fin m => fun i : Fin n => X i j)

def IsLarsSeq (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (beta : ℕ → Fin m → ℝ) (A : ℕ → Finset (Fin m)) : Prop :=
  A 0 = ∅ ∧
  (∀ j : Fin m, beta 0 j = 0) ∧
  (∀ k : ℕ, k < m → ∃ j : Fin m, j ∉ A k ∧ A (k + 1) = A k ∪ {j}) ∧
  (∀ k : ℕ, k ≤ m → ∀ j : Fin m, beta k j ≠ 0 ↔ j ∈ A k)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ),
  larsStandardized n m X y →
  ∀ (beta : ℕ → Fin m → ℝ) (A : ℕ → Finset (Fin m)),
  IsLarsSeq n m X y beta A →
  ∀ (k : ℕ), k ≤ m →
  (Finset.filter (fun j : Fin m => beta k j ≠ 0) Finset.univ).card = k

end Audit.A3651s27
