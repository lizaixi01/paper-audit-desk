import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s8

def IsDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj u v

def IsTotalDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj u v

noncomputable def gamma {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsDominatingSet G S}

noncomputable def gammaT {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsTotalDominatingSet G S}

noncomputable def cartesianProductGraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) :=
  SimpleGraph.fromRel (fun p q => (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1))

def K2Graph : SimpleGraph Bool :=
  ⊤

def QVert : ℕ → Type
  | 0 => PUnit
  | n + 1 => QVert n × Bool

noncomputable def hypercube : (n : ℕ) → SimpleGraph (QVert n)
  | 0 => ⊥
  | n + 1 => cartesianProductGraph (hypercube n) K2Graph

def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 1 → gammaT (hypercube (n + 1)) = 2 * gamma (hypercube n)

end Audit.A3461s8
