import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7035s1

def gapFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj c d →
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x : V),
    gapFree G →
    (∀ v : V, (G.neighborSet v).ncard ≤ (G.neighborSet x).ncard) →
    ∀ y : V, G.edist x y ≤ (2 : ℕ∞)

end Audit.A7035s1
