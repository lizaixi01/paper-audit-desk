import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s1

open Finset SimpleGraph

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let T := turanGraph (Fintype.card V) G.cliqueNum
    ¬ Nonempty (G ≃g T) →
    ∀ s : ℕ, 2 ≤ s → s ≤ G.cliqueNum →
      Nat.card {C : Finset V // G.IsNClique s C} <
        Nat.card {C : Finset (Fin (Fintype.card V)) // T.IsNClique s C}

end Audit.A3835s1
