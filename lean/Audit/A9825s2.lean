import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9825s2

open Finset
variable {n : ℕ}

def stepOne (i j : Fin n) (S : Finset (Fin n)) :=
  if i ∈ S ∧ j ∉ S then insert j (S.erase i) else S

def stepFam (i j : Fin n) (F : Finset (Finset (Fin n))) :=
  F.image (fun S => if stepOne i j S ∈ F then S else stepOne i j S)

def admissible (r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card = r) ∧ ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def hm (r : ℕ) (X : Finset (Fin n)) (z : Fin n) :=
  insert X (((univ : Finset (Fin n)).powersetCard r).filter
    (fun S => z ∈ S ∧ (S ∩ X).Nonempty))

def ofTypeH (r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ (X : Finset (Fin n)) (z : Fin n), X.card = r ∧ z ∉ X ∧ F = hm r X z

def claim_1 : Prop :=
  ∀ (n r : ℕ), 2 ≤ r → 2*r < n →
    ∀ (P : Finset (Finset (Fin n))) (X : Finset (Fin n)) (i j : Fin n),
      X.card = r → j ∉ X → i ∈ X → admissible r P →
      stepFam i j P = hm r X j → P ≠ hm r X j →
      let X' := insert i (X.erase j)
      P = hm r X' i ∧ ofTypeH r P

end Audit.A9825s2
