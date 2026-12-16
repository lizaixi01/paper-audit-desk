import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s17

noncomputable def edgeVertexDist {V : Type*} (G : SimpleGraph V) (v : V) (e : V × V) : ℕ :=
  min (G.dist e.1 v) (G.dist e.2 v)

noncomputable def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ e f : V × V, G.Adj e.1 e.2 → G.Adj f.1 f.2 →
    ¬ ((e.1 = f.1 ∧ e.2 = f.2) ∨ (e.1 = f.2 ∧ e.2 = f.1)) →
    ∃ w ∈ S, edgeVertexDist G w e ≠ edgeVertexDist G w f

noncomputable def edim {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (n : ℕ),
    G.Connected → Fintype.card V = n → edim G = n - 1 →
    ∀ u v : V, u ≠ v → (G.neighborSet u ∩ G.neighborSet v).Nonempty

end Audit.A3322s17
