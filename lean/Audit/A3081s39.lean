import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s39

open Finset

def uniform (n r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, A ⊆ Icc 1 n ∧ A.card = r

def intersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B

def compress (i j : ℕ) (F : Finset (Finset ℕ)) :=
  UV.compression ({j} : Finset ℕ) {i} F

def hmFamily (n r z : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X ((((Icc 1 n).powersetCard r).filter (fun A => z ∈ A)).filter
    (fun A => ¬ Disjoint A X))

def centerCase (n r i j : ℕ) (X : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  2 ≤ r ∧ 2*r < n ∧ j ∈ Icc 1 n ∧ i ∈ Icc 1 n ∧ j < i ∧
  X ⊆ Icc 1 n ∧ X.card = r ∧ j ∉ X ∧ i ∈ X ∧
  uniform n r F ∧ intersecting F ∧ compress i j F = hmFamily n r j X ∧ F ≠ hmFamily n r j X

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n r i j : ℕ, ∀ X F, centerCase n r i j X F →
    ∀ Z : Finset ℕ, Z ∈ F → Z ∉ hmFamily n r j X → i ∈ Z → j ∉ Z →
    ∀ v ∈ Z.erase i, ∀ u ∈ Icc 1 n \ insert j Z, (Z ∩ X = {i,v} → u ∈ X) →
    ∀ W ∈ hmFamily n r j X, j ∈ W → u ∈ W → ¬Disjoint W (X\Z) →
      ¬Disjoint W ((Icc 1 n \ insert j X)\Z) → Disjoint W Z →
      Disjoint (insert i (W.erase j)) (insert j ((insert u (Z.erase v)).erase i))

end Audit.A3081s39
