import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s9

def eRest {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : ℕ :=
  ((G.induce (s : Set V)).edgeFinset).card

def eCross {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (B C : Finset V) : ℕ :=
  ((B ×ˢ C).filter (fun p => G.Adj p.1 p.2)).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C : Finset V) (x : V),
    x ∈ A →
    B = A \ G.neighborFinset x →
    C = A \ B →
    (∀ y ∈ A, ((G.neighborFinset y) ∩ A).card ≤ ((G.neighborFinset x) ∩ A).card) →
    2 * eRest G B + eCross G B C =
      ∑ y ∈ B, ((G.neighborFinset y) ∩ A).card ∧
    ∑ y ∈ B, ((G.neighborFinset y) ∩ A).card ≤ B.card * C.card

end Audit.A2878s9
