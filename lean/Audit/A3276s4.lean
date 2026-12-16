import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s4

noncomputable def closedNeighborhood {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  @Finset.filter V (fun u => u ∈ S ∨ ∃ v ∈ S, G.Adj u v) (fun u => Classical.propDecidable _) Finset.univ
noncomputable def remainderSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ \ closedNeighborhood G S
def isIsolating {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ remainderSet G S, ∀ v ∈ remainderSet G S, u ≠ v → ¬ G.Adj u v
noncomputable def isolationNumber {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, isIsolating G S ∧ S.card = k}
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), isolationNumber G = 0 ↔ G = (⊤ : SimpleGraph V)ᶜ

end Audit.A3276s4
