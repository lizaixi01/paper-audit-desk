import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s55

def bookAdj (t : ℕ) (u v : Fin (t + 2)) : Prop :=
  u ≠ v ∧ (u.val < 2 ∨ v.val < 2)

def bipartiteAdj (a b : ℕ) (u v : Fin a ⊕ Fin b) : Prop :=
  (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)

def containsRel {α β : Type*} (R : α → α → Prop) (S : β → β → Prop) : Prop :=
  ∃ f : α → β, Function.Injective f ∧ ∀ u v : α, R u v → S (f u) (f v)

def commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (G.neighborFinset u ∩ G.neighborFinset v).card

def chainNine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) (u : V) : Prop :=
  let A : Finset V := G.neighborFinset u
  let B : Finset V := Finset.univ \ (A ∪ {u})
  (∑ v ∈ A, ((G.degree v : ℤ) - (k : ℤ) - 1))
      = ∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ)
  ∧ (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ))
      = ∑ w ∈ B, ((G.neighborFinset w ∩ A).card : ℤ)
  ∧ (∑ w ∈ B, ((G.neighborFinset w ∩ A).card : ℤ))
      = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ)
  ∧ (∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ))
      = ((Fintype.card V : ℤ) - (G.degree u : ℤ) - 1) * (l : ℤ)

def claim_1 : Prop :=
  ∀ (k l : ℕ), k ≤ l →
  ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    ¬ containsRel (bookAdj (k + 1)) G.Adj →
    ¬ containsRel (bipartiteAdj 2 (l + 1)) G.Adj →
    (∀ u : V, chainNine G k l u) →
    (∀ u v : V, G.Adj u v → commonNeighbors G u v = k)
    ∧ (∀ u v : V, u ≠ v → ¬ G.Adj u v → commonNeighbors G u v = l)

end Audit.A3835s55
