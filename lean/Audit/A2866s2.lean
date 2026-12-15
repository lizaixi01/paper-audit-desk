import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s2

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V)
    (R : Finset V) (hR : R.Nonempty) (hclique : G.IsClique (R : Set V)),
    let last : V := R.max' hR
    let N : Set V := {v | ∀ w ∈ R, G.Adj w v}
    let P : Set V := {v ∈ N | last < v}
    let X : Set V := {v ∈ N | v < last}
    N = P ∪ X ∧ Disjoint P X

end Audit.A2866s2
