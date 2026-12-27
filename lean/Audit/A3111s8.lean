import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s8

def HasExactlyTwoNeighbors (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧
    ∀ w : Fin n, G.Adj v w → w = a ∨ w = b

def IsCycleGraph (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ (∀ u v : Fin n, Relation.ReflTransGen G.Adj u v) ∧
    ∀ v : Fin n, HasExactlyTwoNeighbors n G v

def IsEdgeEnumeration (n : ℕ) (G : SimpleGraph (Fin n))
    (e : Fin n → Finset (Fin n)) : Prop :=
  (∀ j : Fin n, (e j).card = 2 ∧
    ∀ u ∈ e j, ∀ v ∈ e j, u ≠ v → G.Adj u v) ∧
  (∀ u v : Fin n, G.Adj u v → ∃! j : Fin n, u ∈ e j ∧ v ∈ e j)

def incidenceMatrix (n : ℕ) (e : Fin n → Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i ∈ e j then 1 else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (e : Fin n → Finset (Fin n)),
    IsCycleGraph n G → IsEdgeEnumeration n G e →
      (Odd n →
        Matrix.det (incidenceMatrix n e) = 2 ∨
        Matrix.det (incidenceMatrix n e) = -2) ∧
      (Even n → Matrix.det (incidenceMatrix n e) = 0)

end Audit.A3111s8
