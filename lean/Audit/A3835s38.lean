import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s38

def bookFree (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ¬ ∃ a b : V, G.Adj a b ∧
    ∃ S : Finset V, S.card = r ∧ ∀ v ∈ S, G.Adj a v ∧ G.Adj b v

def completeBipartiteFree (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p q : ℕ) : Prop :=
  ¬ ∃ P Q : Finset V, P.card = p ∧ Q.card = q ∧ Disjoint P Q ∧
    ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b

def crossEdgeCount (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun pq => G.Adj pq.1 pq.2)).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k l Δ : ℕ) (u : V),
    Fintype.card V = n →
    k ≤ l →
    (∀ v : V, G.degree v ≤ Δ) →
    (∃ v : V, G.degree v = Δ) →
    bookFree V G (k + 1) →
    completeBipartiteFree V G 2 (l + 1) →
    let A : Finset V := G.neighborFinset u
    let B : Finset V := Finset.univ \ (G.neighborFinset u ∪ {u})
    (∑ v ∈ A, ((G.degree v : ℤ) - (k : ℤ) - 1))
        ≤ (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ)) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ))
        = (crossEdgeCount V G A B : ℤ) ∧
    (crossEdgeCount V G A B : ℤ)
        = (∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ)) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ))
        ≤ ((n : ℤ) - (G.degree u : ℤ) - 1) * (l : ℤ)

end Audit.A3835s38
