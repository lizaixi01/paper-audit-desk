import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s2

def isKPlex (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v : V, Set.ncard {u : V | ¬ G.Adj v u} ≤ k

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      isKPlex k G → 2 * k - 1 ≤ Fintype.card V →
      G.Connected ∧ G.diam ≤ 2) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      isKPlex k G ∧ Fintype.card V ≤ 2 * k - 2 ∧ ¬ G.Connected)

end Audit.A2755s2
