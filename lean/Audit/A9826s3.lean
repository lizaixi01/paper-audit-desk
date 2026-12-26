import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9826s3

open Finset
variable {n : ℕ}

def stepOne (i j : Fin n) (S : Finset (Fin n)) :=
  if i ∈ S ∧ j ∉ S then insert j (S.erase i) else S

def stepFam (i j : Fin n) (F : Finset (Finset (Fin n))) :=
  F.image (fun S => if stepOne i j S ∈ F then S else stepOne i j S)

def admissible (r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card = r) ∧ ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def triFam (X : Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard 3).filter (fun S => 2 ≤ (S ∩ X).card)

def ofTypeK (F : Finset (Finset (Fin n))) : Prop :=
  ∃ X : Finset (Fin n), X.card = 3 ∧ F = triFam X

def claim_1 : Prop :=
  ∀ (n : ℕ), 6 < n → ∀ (P : Finset (Finset (Fin n))) (i j k l y : Fin n),
    let X : Finset (Fin n) := {j,k,l}
    let X' : Finset (Fin n) := {i,k,l}
    let G := triFam X
    let Z : Finset (Fin n) := {i,k,y}
    X.card = 3 → i ∉ X → y ∉ X → admissible 3 P → stepFam i j P = G →
    P ≠ G → Z ∈ P → Z ∉ G →
    (∀ w : Fin n, w ∉ X → w ≠ y →
      let W : Finset (Fin n) := {j,l,w}
      W ∈ G ∧ W ∩ Z = ∅ ∧ W ∉ P ∧ ({i,l,w} : Finset (Fin n)) ∈ P ∧
      ∀ v : Fin n, v ∉ X → v ≠ w →
        let V : Finset (Fin n) := {j,k,v}
        V ∈ G ∧ V ∩ W = ∅ ∧ V ∉ P ∧ ({i,k,v} : Finset (Fin n)) ∈ P) ∧
    (∀ u : Fin n, u ∉ X → ({k,l,u} : Finset (Fin n)) ∈ G ∩ P) ∧
    G = triFam X' ∧ ofTypeK P

end Audit.A9826s3
