import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1729

open scoped BigOperators

def forestLowerBound {k : Nat} (n : Nat) (order : Fin k → Nat) : Nat :=
  let evens := (Finset.univ.filter (fun i => order i % 2 = 0)).card
  let epsilon := if evens = 0 then 1 else 2
  let r := if evens = 1 then 2 else 1
  let s := (∑ i, order i / 2) - epsilon
  max (((∑ i, order i) - 2).choose 2 + 1) (s * n - (s + 1).choose 2 + r)

def pathEdgeLeft {k : Nat} {order : Fin k → Nat} (i : Fin k) (j : Fin (order i - 1)) :
    Σ i, Fin (order i) :=
  ⟨i, ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩⟩

def pathEdgeRight {k : Nat} {order : Fin k → Nat} (i : Fin k) (j : Fin (order i - 1)) :
    Σ i, Fin (order i) :=
  ⟨i, ⟨j.val + 1, by have h := j.isLt; omega⟩⟩

def rainbowCopy {n k : Nat} (order : Fin k → Nat) (color : Fin n → Fin n → Nat) : Prop :=
  ∃ place : (Σ i, Fin (order i)) → Fin n,
    Function.Injective place ∧
      Function.Injective (fun e : Σ i, Fin (order i - 1) =>
        color (place (pathEdgeLeft e.1 e.2)) (place (pathEdgeRight e.1 e.2)))

def claim_1 : Prop :=
  ∀ (n k : Nat) (order : Fin k → Nat), 2 ≤ k →
    (∀ i, 2 ≤ order i) → (∑ i, order i) ≤ n →
    ∃ color : Fin n → Fin n → Nat, (∀ u v, color u v = color v u) ∧
      ¬ rainbowCopy order color ∧
      ∃ colors : Fin (forestLowerBound n order) → Nat,
        Function.Injective colors ∧ ∀ i, ∃ u v, u ≠ v ∧ color u v = colors i

end Audit.A1729
