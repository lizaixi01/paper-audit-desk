import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s5

def isBipartite {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
  ∀ u v : V, G.Adj u v → (u ∈ P ∧ v ∈ Q) ∨ (u ∈ Q ∧ v ∈ P)

def isBiregular {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) : Prop :=
  (∃ dP : ℕ, ∀ u ∈ P, G.degree u = dP) ∧ (∃ dQ : ℕ, ∀ v ∈ Q, G.degree v = dQ)

def isIndependent {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V),
    isBipartite G P Q →
    isBiregular G P Q →
    ∀ (c : ℝ), 0 < c →
      ∀ (P0 Q0 : Finset V),
        P0 ⊆ P → Q0 ⊆ Q →
        isIndependent G (P0 ∪ Q0) →
        ((P0.card : ℝ) + c * (Q0.card : ℝ) ≤ max (P.card : ℝ) (c * (Q.card : ℝ))) ∧
        (G.Connected →
          (P0.card : ℝ) + c * (Q0.card : ℝ) = max (P.card : ℝ) (c * (Q.card : ℝ)) →
          P0 ∪ Q0 = P ∨ P0 ∪ Q0 = Q)

end Audit.A4123s5
