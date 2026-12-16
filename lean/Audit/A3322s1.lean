import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s1

def IsMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s ∈ S, G.edist s x ≠ G.edist s y

noncomputable def vertexEdgeDistance {V : Type*} (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ∞ :=
  Sym2.lift ⟨fun a b => min (G.edist v a) (G.edist v b), fun a b => min_comm _ _⟩ e

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ s ∈ S, vertexEdgeDistance G s e₁ ≠ vertexEdgeDistance G s e₂

noncomputable def metricDimension {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsMetricGenerator G S}

noncomputable def edgeMetricDimension {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

def claim_1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    edgeMetricDimension (SimpleGraph.pathGraph n) = 1 ∧
    metricDimension (SimpleGraph.pathGraph n) = 1 ∧
    edgeMetricDimension (SimpleGraph.cycleGraph n) = 2 ∧
    metricDimension (SimpleGraph.cycleGraph n) = 2 ∧
    edgeMetricDimension (⊤ : SimpleGraph (Fin n)) = n - 1 ∧
    metricDimension (⊤ : SimpleGraph (Fin n)) = n - 1 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected →
      (edgeMetricDimension G = 1 ↔ Nonempty (SimpleGraph.Iso G (SimpleGraph.pathGraph n)))

end Audit.A3322s1
