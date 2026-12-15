import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s6

def IsDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∉ S → ∃ w ∈ S, G.Adj v w

def IsTotalDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ w ∈ S, G.Adj v w

noncomputable def dominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominatingSet G S}

noncomputable def totalDominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsTotalDominatingSet G S}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.IsBipartite →
      totalDominationNumber (G.boxProd (⊤ : SimpleGraph (Fin 2))) = 2 * dominationNumber G

end Audit.A3461s6
