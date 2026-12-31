import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s12

def rawFeasible {n p : Nat} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (ε : ℝ) (b : Fin p → ℝ) : Prop :=
  ∀ i : Fin n, |y i - Matrix.mulVec X b i| < ε

def rawMin {n p : Nat} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (ε : ℝ) (b : Fin p → ℝ) : Prop :=
  rawFeasible X y ε b ∧
    ∀ c : Fin p → ℝ, rawFeasible X y ε c →
      (∑ j : Fin p, |b j|) ≤ (∑ j : Fin p, |c j|)

def columnsUnit {n p : Nat} (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1

def orthogonalMatrix {n : Nat} (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose U * U = 1

def claim_1 : Prop :=
  ∃ (n p : Nat) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (b c : Fin p → ℝ),
    0 < n ∧ 0 < p ∧ columnsUnit X ∧ orthogonalMatrix U ∧ 0 < ε ∧
    rawMin X y ε b ∧
    rawMin (U * X) (Matrix.mulVec U y) ε c ∧
    (¬ rawMin (U * X) (Matrix.mulVec U y) ε b ∨
      ¬ rawMin X y ε c)

end Audit.A10232s12
