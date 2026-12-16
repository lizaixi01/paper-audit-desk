import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s6

open MeasureTheory Classical

structure FeynmanGraph (d : ℕ) where
  n : ℕ
  pos : Fin n → EuclideanSpace ℝ (Fin d)
  zero : Fin n
  one : Fin n
  z : Fin n
  edge : Fin n → Fin n → ℕ
  edge_symm : ∀ u v, edge u v = edge v u
  edge_diag : ∀ v, edge v v = 0
  zero_pos : pos zero = 0
  one_norm : ‖pos one‖ = 1
  z_ne_zero : pos z ≠ 0
  z_ne_one : pos z ≠ pos one
  zero_ne_one : zero ≠ one
  zero_ne_z : zero ≠ z
  one_ne_z : one ≠ z

def isLabel {d : ℕ} (G : FeynmanGraph d) (v : Fin G.n) : Prop :=
  v = G.zero ∨ v = G.one ∨ v = G.z

noncomputable def quadric {d : ℕ} (G : FeynmanGraph d)
    (x : Fin G.n → EuclideanSpace ℝ (Fin d)) (u v : Fin G.n) : ℝ :=
  ‖x u - x v‖ ^ 2

noncomputable def integrand {d : ℕ} (G : FeynmanGraph d)
    (x : Fin G.n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ u : Fin G.n, ∏ v ∈ Finset.Ioi u,
    Real.rpow (quadric G x u v) ((-(d - 2 : ℝ) / 2) * (G.edge u v : ℝ))

noncomputable def graphicalMeasure {d : ℕ} (G : FeynmanGraph d) :
    Measure (Fin G.n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun v => if isLabel G v then Measure.dirac (G.pos v) else volume)

noncomputable def graphicalConvergent {d : ℕ} (G : FeynmanGraph d) : Prop :=
  Integrable (integrand G) (graphicalMeasure G)

structure Subgraph {d : ℕ} (G : FeynmanGraph d) where
  edge : Fin G.n → Fin G.n → ℕ
  le : ∀ u v, edge u v ≤ G.edge u v
  symm : ∀ u v, edge u v = edge v u
  diag : ∀ v, edge v v = 0

noncomputable def Subgraph.edgeCount {d : ℕ} {G : FeynmanGraph d} (g : Subgraph G) : ℕ :=
  ∑ u : Fin G.n, ∑ v ∈ Finset.Ioi u, g.edge u v

noncomputable def Subgraph.vertices {d : ℕ} {G : FeynmanGraph d} (g : Subgraph G) :
    Finset (Fin G.n) :=
  Finset.univ.filter (fun v => ∃ w : Fin G.n, 0 < g.edge v w)

noncomputable def Subgraph.vertexCount {d : ℕ} {G : FeynmanGraph d} (g : Subgraph G) : ℕ :=
  g.vertices.card

noncomputable def Subgraph.labelCount {d : ℕ} {G : FeynmanGraph d} (g : Subgraph G) : ℕ :=
  (g.vertices.filter (fun v => isLabel G v)).card

noncomputable def Subgraph.isInternal {d : ℕ} {G : FeynmanGraph d}
    (g : Subgraph G) (v : Fin G.n) : Prop :=
  v ∈ g.vertices ∧ ¬ isLabel G v ∧ ∀ w : Fin G.n, g.edge v w = G.edge v w

noncomputable def Subgraph.internalCount {d : ℕ} {G : FeynmanGraph d} (g : Subgraph G) : ℕ :=
  (g.vertices.filter (fun v => g.isInternal v)).card

noncomputable def infraredFinite {d : ℕ} (G : FeynmanGraph d) : Prop :=
  ∀ g : Subgraph G, 0 < g.edgeCount →
    (d - 2 : ℝ) * (g.edgeCount : ℝ) > (d : ℝ) * (g.internalCount : ℝ)

noncomputable def ultravioletFinite {d : ℕ} (G : FeynmanGraph d) : Prop :=
  ∀ g : Subgraph G, 0 < g.edgeCount → g.labelCount ≤ 1 →
    (d - 2 : ℝ) * (g.edgeCount : ℝ) < (d : ℝ) * ((g.vertexCount : ℝ) - 1)

def claim_1 : Prop :=
  ∀ (d : ℕ) (hd : 2 < d) (G : FeynmanGraph d),
    graphicalConvergent G ↔ infraredFinite G ∧ ultravioletFinite G

end Audit.A3410s6
