import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Audit.A2408

open scoped BigOperators

def localDegree {n : Nat} (multiplicity : Fin n → Fin n → Nat)
    (v : Fin n) (X : Finset (Fin n)) : Nat := ∑ u ∈ X, multiplicity v u

def easySides {n : Nat} (m : Fin n → Fin n → Nat) (A B : Finset (Fin n))
    (uA uB : Fin n → Nat) : Prop :=
  (∀ v, (uA v < localDegree m v Finset.univ ∨ uB v < localDegree m v Finset.univ) →
    v ∈ A ∨ v ∈ B) ∧
  (∀ v ∈ A, uA v < localDegree m v Finset.univ →
    ∀ w, m v w ≠ 0 → w ∈ A ∨ w ∈ B) ∧
  (∀ v ∈ B, uB v < localDegree m v Finset.univ →
    ∀ w, m v w ≠ 0 → w ∈ A ∨ w ∈ B)

def edgeCount {n : Nat} (m : Fin n → Fin n → Nat) : Nat :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), m i j

def printedDegreeIn {n : Nat} (m : Fin n → Fin n → Nat)
    (v : Fin n) (_S : Finset (Fin n)) : Nat :=
  ∑ i ∈ ({v} : Finset (Fin n)),
    ∑ j ∈ ({v} : Finset (Fin n)).filter (fun j => i < j), m i j

def claim_1 : Prop :=
  ∀ (n : Nat) (m : Fin n → Fin n → Nat) (A B X Y : Finset (Fin n))
    (uA uB : Fin n → Nat),
    (∀ v, m v v = 0) → (∀ v w, m v w = m w v) →
    (∀ v, uA v ≤ edgeCount m ∧ uB v ≤ edgeCount m) →
    A.Nonempty → B.Nonempty → A ⊆ X → B ⊆ Y →
    Disjoint X Y → X ∪ Y = Finset.univ → easySides m A B uA uB →
    (((∀ v ∈ X, printedDegreeIn m v X ≤ uA v) ∧
       (∀ v ∈ Y, printedDegreeIn m v Y ≤ uB v)) ↔
     ((∀ v ∈ A, printedDegreeIn m v A ≤ uA v) ∧
       (∀ v ∈ B, printedDegreeIn m v B ≤ uB v)))

end Audit.A2408
