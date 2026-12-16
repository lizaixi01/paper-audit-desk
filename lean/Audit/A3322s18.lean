import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s18

noncomputable def vertexEdgeDist {V : Type} (G : SimpleGraph V) (e : Sym2 V) (v : V) : ℕ :=
  Sym2.lift ⟨fun u w => min (G.dist u v) (G.dist w v), fun x y => min_comm (G.dist x v) (G.dist y v)⟩ e

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ s ∈ S, vertexEdgeDist G e₁ s ≠ vertexEdgeDist G e₂ s

noncomputable def edgeMetricDimension {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k}

noncomputable def vertexDegree {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {x : V // G.Adj v x}

def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (n : ℕ), G.Connected → Nat.card V = n →
    (∃ v : V, vertexDegree G v = n - 1) →
    edgeMetricDimension G = n - 1 ∨ edgeMetricDimension G = n - 2

end Audit.A3322s18
