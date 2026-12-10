import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

namespace Audit.A1778

abbrev Arm (n : Nat) (r : Fin n → Nat) := Σ v : Fin n, Fin (r v)

structure CoronaChoice (n m : Nat) (r : Fin n → Nat) where
  base : Finset (Fin n)
  centers : Finset (Arm n r)
  leaves : Finset (Arm n r)
  edges : Finset (Fin m)

def leavesAt {n : Nat} {r : Fin n → Nat} (X : Finset (Fin n)) : Finset (Arm n r) :=
  Finset.univ.filter (fun a => a.1 ∈ X)

def missedEdges {n m : Nat} (a b : Fin m → Fin n) (X : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => a e ∉ X ∧ b e ∉ X)

def incidentEdges {n m : Nat} (a b : Fin m → Fin n) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => a e = v ∨ b e = v)

def coronaCost {n m : Nat} (r : Fin n → Nat) (a b : Fin m → Fin n)
    (X : Finset (Fin n)) : Nat :=
  X.card+(leavesAt (r := r) X).card+(missedEdges a b X).card

def coronaCount {n m : Nat} {r : Fin n → Nat} (D : CoronaChoice n m r) : Nat :=
  D.base.card + D.centers.card + D.leaves.card + D.edges.card

def localCertified {n m : Nat} {r : Fin n → Nat} (a b : Fin m → Fin n)
    (D : CoronaChoice n m r) : Prop :=
  D.centers = Finset.univ ∧ D.leaves = leavesAt D.base ∧
    missedEdges a b D.base ⊆ D.edges ∧
    (∀ e ∈ D.edges, a e ∈ D.base ↔ b e ∈ D.base) ∧
    (∀ v ∈ D.base, (incidentEdges a b v \ D.edges).card ≠ 1)

def claim_1 : Prop :=
  ∀ (n m : Nat) (r : Fin n → Nat) (a b : Fin m → Fin n),
    (∀ v : Fin n, 1 ≤ r v) → (∀ e : Fin m, a e ≠ b e) →
    ∃ X : Finset (Fin n), (∀ Y, coronaCost r a b X ≤ coronaCost r a b Y) ∧
      ∃ D : CoronaChoice n m r, localCertified a b D ∧
        coronaCount D = (Finset.univ : Finset (Arm n r)).card + coronaCost r a b X ∧
        ∀ D' : CoronaChoice n m r, localCertified a b D' → coronaCount D ≤ coronaCount D'

end Audit.A1778
