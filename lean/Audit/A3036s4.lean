import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s4

def GraphEdge (V : Type) (G : SimpleGraph V) : Type :=
  {s : Finset V // s.card = 2 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v}

structure FiniteSimpleGraph where
  V : Type
  instFintype : Fintype V
  graph : SimpleGraph V

noncomputable def graphEdgeFintype (V : Type) [Fintype V] (G : SimpleGraph V) :
    Fintype (GraphEdge V G) := by
  classical
  unfold GraphEdge
  infer_instance

noncomputable def triangulate (X : FiniteSimpleGraph) : FiniteSimpleGraph where
  V := X.V ⊕ GraphEdge X.V X.graph
  instFintype := by
    letI : Fintype X.V := X.instFintype
    letI : Fintype (GraphEdge X.V X.graph) := graphEdgeFintype X.V X.graph
    infer_instance
  graph :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl u, Sum.inl v => X.graph.Adj u v
        | Sum.inl u, Sum.inr e => u ∈ e.1
        | Sum.inr e, Sum.inl u => u ∈ e.1
        | Sum.inr e, Sum.inr f => False
      symm := Std.Symm.mk (fun {x y} h =>
        match x, y, h with
        | Sum.inl u, Sum.inl v, h => X.graph.adj_symm h
        | Sum.inl u, Sum.inr e, h => h
        | Sum.inr e, Sum.inl u, h => h
        | Sum.inr e, Sum.inr f, h => h)
      loopless := Std.Irrefl.mk (fun x h =>
        match x, h with
        | Sum.inl u, h => X.graph.loopless.irrefl u h
        | Sum.inr e, h => h) }

def IsConnected (X : FiniteSimpleGraph) : Prop :=
  Nonempty X.V ∧ ∀ u v : X.V, Relation.ReflTransGen X.graph.Adj u v

noncomputable def N0 (X : FiniteSimpleGraph) : Nat := by
  letI : Fintype X.V := X.instFintype
  exact Fintype.card X.V

noncomputable def E0 (X : FiniteSimpleGraph) : Nat := by
  letI : Fintype X.V := X.instFintype
  letI : Fintype (GraphEdge X.V X.graph) := graphEdgeFintype X.V X.graph
  exact Fintype.card (GraphEdge X.V X.graph)

noncomputable def tauIter (n : Nat) (X : FiniteSimpleGraph) : FiniteSimpleGraph :=
  Nat.rec (motive := fun _ => FiniteSimpleGraph) X (fun _ prev => triangulate prev) n

noncomputable def vertexDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Nat := by
  classical
  exact ((Finset.univ : Finset V).filter (fun w => G.Adj v w)).card

noncomputable def dirichletEnergy {V : Type} [Fintype V] (G : SimpleGraph V)
    (φ : V → ℝ) : ℝ := by
  classical
  exact (1 / 2 : ℝ) *
    (∑ u : V, ∑ v : V, if G.Adj u v then (φ u - φ v) ^ 2 else 0)

noncomputable def resistanceDistance {V : Type} [Fintype V] (G : SimpleGraph V)
    (i j : V) : ℝ :=
  (sInf {t : ℝ | ∃ φ : V → ℝ, φ i = 1 ∧ φ j = 0 ∧ t = dirichletEnergy G φ})⁻¹

noncomputable def KfStar (X : FiniteSimpleGraph) : ℝ := by
  letI : Fintype X.V := X.instFintype
  classical
  exact (1 / 2 : ℝ) *
    (∑ i : X.V, ∑ j : X.V,
      if i ≠ j then
        (vertexDegree X.graph i : ℝ) * (vertexDegree X.graph j : ℝ) *
          resistanceDistance X.graph i j
      else 0)

def claim_1 : Prop :=
  ∀ (X : FiniteSimpleGraph), IsConnected X →
    ∀ (n : Nat), 0 < n →
      (KfStar (tauIter n X) =
        (6 : ℝ) * KfStar (tauIter (n - 1) X)
          - (2 : ℝ) * (3 : ℝ) ^ (n - 1) * (N0 X : ℝ) * (E0 X : ℝ)
          + ((5 : ℝ) * (3 : ℝ) ^ (2 * n - 2) + (3 : ℝ) ^ (n - 1)) *
              (E0 X : ℝ) ^ 2
      ∧
      KfStar (tauIter n X) =
        (6 : ℝ) ^ n * KfStar X
          + ((2 : ℝ) * (3 : ℝ) ^ (n - 1) - (4 : ℝ) * (6 : ℝ) ^ (n - 1)) *
              (N0 X : ℝ) * (E0 X : ℝ)
          + ((5 : ℝ) * (3 : ℝ) ^ (2 * n - 1) - (8 : ℝ) * (6 : ℝ) ^ (n - 1)
              - (3 : ℝ) ^ (n - 1)) * (E0 X : ℝ) ^ 2)

end Audit.A3036s4
