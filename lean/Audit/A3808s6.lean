import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s6

structure WeightedGraph (V : Type) [Fintype V] [LinearOrder V] where
  graph : SimpleGraph V
  edges : Finset (V × V)
  edge_lt : ∀ e ∈ edges, e.1 < e.2
  edge_adj : ∀ e ∈ edges, graph.Adj e.1 e.2
  edge_iff : ∀ u v : V, graph.Adj u v ↔
    ∃ e ∈ edges, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)
  weight : V × V → ℝ
  weight_pos : ∀ e ∈ edges, 0 < weight e
  connected : graph.Connected

noncomputable def graphEnergy {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedGraph V) (x : V → ℝ) : ℝ :=
  ∑ e ∈ G.edges, G.weight e * (x e.1 - x e.2) ^ 2

noncomputable def effectiveResistance {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedGraph V) (e : V × V) : ℝ :=
  sInf {y : ℝ | ∃ x : V → ℝ, x e.1 - x e.2 = 1 ∧
    (∑ u : V, x u) = 0 ∧ y = graphEnergy G x}

def drawCount {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedGraph V) (q : ℕ)
    (f : Fin q → {e : V × V // e ∈ G.edges}) (e : V × V) : ℕ :=
  (Finset.univ.filter fun i => (f i).1 = e).card

noncomputable def sampledEnergy {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedGraph V) (p : V × V → ℝ) (q : ℕ)
    (f : Fin q → {e : V × V // e ∈ G.edges}) (x : V → ℝ) : ℝ :=
  ∑ e ∈ G.edges,
    (G.weight e * (drawCount G q f e : ℝ) / ((q : ℝ) * p e)) *
      (x e.1 - x e.2) ^ 2

noncomputable def drawProbability {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedGraph V) (p : V × V → ℝ) (q : ℕ)
    (f : Fin q → {e : V × V // e ∈ G.edges}) : ℝ :=
  ∏ i : Fin q, p (f i).1

noncomputable def guaranteeProbability {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedGraph V) (p : V × V → ℝ) (q : ℕ) (ε α : ℝ) : ℝ :=
  ∑ f : Fin q → {e : V × V // e ∈ G.edges},
    Set.indicator
      {f : Fin q → {e : V × V // e ∈ G.edges} |
        ∀ x : V → ℝ,
          (1 - ε * α) * sampledEnergy G p q f x ≤ graphEnergy G x ∧
          graphEnergy G x ≤ (1 + ε * α) * sampledEnergy G p q f x}
      (fun f => drawProbability G p q f) f

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V]
    (G : WeightedGraph V) (ε α : ℝ) (Z : V × V → ℝ)
    (q : ℕ) (p : V × V → ℝ),
    0 < ε ∧
    1 ≤ α ∧
    0 < q ∧
    (∀ e ∈ G.edges, effectiveResistance G e / α ≤ Z e) ∧
    (∑ e ∈ G.edges, G.weight e * Z e) ≤
      α * (∑ e ∈ G.edges, G.weight e * effectiveResistance G e) ∧
    (0 < ∑ e ∈ G.edges, G.weight e * Z e) ∧
    (∀ e ∈ G.edges,
      p e = (G.weight e * Z e) / (∑ f ∈ G.edges, G.weight f * Z f)) →
    guaranteeProbability G p q ε α ≥ 1 / 2

end Audit.A3808s6
