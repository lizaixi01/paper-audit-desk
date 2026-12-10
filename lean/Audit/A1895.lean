import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace Audit.A1895

def closedUnion {n : Nat} (neighbors : Fin n → Finset (Fin n)) (I : Finset (Fin n)) :
    Finset (Fin n) :=
  I.biUnion (fun x => insert x (neighbors x))

def commonNeighbors {n : Nat} (neighbors : Fin n → Finset (Fin n)) (C : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun x => ∀ y ∈ C, x ∈ neighbors y)

def claim_1 : Prop :=
  ∀ (n d : Nat) (neighbors : Fin n → Finset (Fin n)) (I : Finset (Fin n)),
    (∀ x, (neighbors x).card ≤ d) →
    n-I.card*(d+1) ≤ (Finset.univ \ closedUnion neighbors I).card

def claim_2 : Prop :=
  ∀ (n r : Nat) (neighbors : Fin n → Finset (Fin n)) (C : Finset (Fin n)),
    C.Nonempty → (∀ x, x ∉ neighbors x) → (∀ x, (neighbors x).card ≤ r) →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → y ∈ neighbors x) →
    (commonNeighbors neighbors C).card ≤ r+1-C.card

end Audit.A1895
