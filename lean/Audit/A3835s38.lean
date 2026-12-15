import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s38

def noBookSucc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ k

def noK2Succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ l

def numEdgesBetween {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k l : ℕ) (u : V),
    k ≤ l → noBookSucc G k → noK2Succ G l →
    let A := G.neighborFinset u
    let B := (Finset.univ : Finset V) \ (A ∪ {u})
    (∑ v ∈ A, ((G.degree v : ℤ) - (k : ℤ) - 1))
        ≤ ∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ)
    ∧ (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ)) = (numEdgesBetween G A B : ℤ)
    ∧ (numEdgesBetween G A B : ℤ) = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ)
    ∧ (∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ))
        ≤ ((Fintype.card V : ℤ) - (G.degree u : ℤ) - 1) * (l : ℤ)

end Audit.A3835s38
