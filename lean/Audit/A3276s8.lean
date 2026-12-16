import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s8

def closedNeighborhood {V : Type*} (G : SimpleGraph V) (S : Finset V) : Set V :=
  (S : Set V) ∪ {u : V | ∃ v ∈ S, G.Adj u v}

def isolatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v : V, u ∉ closedNeighborhood G S → v ∉ closedNeighborhood G S → ¬ G.Adj u v

noncomputable def isolationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, isolatingSet G S ∧ S.card = k}

noncomputable def degreeOf {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {u : V // G.Adj v u}

noncomputable def minimumDegree {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ⨅ v : V, degreeOf G v

def complGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph V :=
  Gᶜ

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
    minimumDegree G ≤ 1 → isolationNumber (complGraph G) = 1

end Audit.A3276s8
