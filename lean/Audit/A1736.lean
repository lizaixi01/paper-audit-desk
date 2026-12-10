import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace Audit.A1736

open scoped BigOperators

def halfEdgeDegree {n m : Nat} (owner : Fin (2*m) → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun a => owner a = u)).card

def oneDegreeCount {n m : Nat} (owner : Fin (2*m) → Fin n) : Nat :=
  (Finset.univ.filter (fun u => halfEdgeDegree owner u = 1)).card

def configurationMatchings (m : Nat) : Finset (Fin (2*m) → Fin (2*m)) :=
  Finset.univ.filter (fun partner => ∀ a, partner (partner a) = a ∧ partner a ≠ a)

def edgeComponents {n m : Nat} (owner : Fin (2*m) → Fin n)
    (partner : Fin (2*m) → Fin (2*m)) : Nat :=
  (Finset.univ.filter (fun a => a < partner a ∧
    halfEdgeDegree owner (owner a) = 1 ∧ halfEdgeDegree owner (owner (partner a)) = 1)).card

def expectedEdgeComponents {n m : Nat} (owner : Fin (2*m) → Fin n) : ℚ :=
  ((∑ f ∈ configurationMatchings m, edgeComponents owner f : Nat) : ℚ) /
    ((configurationMatchings m).card : ℚ)

def feasibleDegreeSequence {n m : Nat} (owner : Fin (2*m) → Fin n) : Prop :=
  ∃ adj : Fin n → Fin n → Bool, (∀ u, adj u u = false) ∧ (∀ u v, adj u v = adj v u) ∧
    ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = halfEdgeDegree owner u

def claim_1 : Prop :=
  ∀ (n m : Nat) (owner : Fin (2*m) → Fin n), 1 < m →
    (∀ u, 0 < halfEdgeDegree owner u) → feasibleDegreeSequence owner →
    expectedEdgeComponents owner = (((oneDegreeCount owner).choose 2 : Nat) : ℚ) / ((m : ℚ) - 1)

end Audit.A1736
