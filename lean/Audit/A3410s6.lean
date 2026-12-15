import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s6

structure FGraph where
  vertices : Finset Int
  edges : Finset (Int × Int)
  integralConvergent : Nat → Nat → Prop

def IsSubgraph (g G : FGraph) : Prop :=
  g.vertices ⊆ G.vertices ∧ g.edges ⊆ G.edges

def AdjacentEdges (v : Int) (edges : Finset (Int × Int)) : Finset (Int × Int) :=
  edges.filter fun e => e.1 == v || e.2 == v

def IsInternal (v : Int) (g G : FGraph) (z : Int) : Bool :=
  decide (v ≠ 0 ∧ v ≠ 1 ∧ v ≠ z) &&
    decide (AdjacentEdges v G.edges ⊆ g.edges)

def InternalVertexCount (g G : FGraph) (z : Int) : Nat :=
  (g.vertices.filter fun v => IsInternal v g G z).card

def EdgeCount (g : FGraph) : Nat :=
  g.edges.card

def MarkedVertexCount (g : FGraph) (z : Int) : Nat :=
  (g.vertices.filter fun v => v == 0 || v == 1 || v == z).card

def InfraredFiniteAt (g G : FGraph) (z : Int) (dim : Nat) : Prop :=
  0 < EdgeCount g ∧
    (dim - 2) * EdgeCount g > dim * InternalVertexCount g G z

def UltravioletFiniteAt (g G : FGraph) (z : Int) (dim : Nat) : Prop :=
  0 < EdgeCount g ∧
    MarkedVertexCount g z ≤ 1 ∧
    (dim - 2) * EdgeCount g < dim * (g.vertices.card - 1)

def InfraredFinite (G : FGraph) (z : Int) (dim : Nat) : Prop :=
  ∀ g : FGraph, IsSubgraph g G → InfraredFiniteAt g G z dim

def UltravioletFinite (G : FGraph) (z : Int) (dim : Nat) : Prop :=
  ∀ g : FGraph, IsSubgraph g G → UltravioletFiniteAt g G z dim

def claim_1 : Prop :=
  ∀ (G : FGraph) (lam dim : Nat) (z : Int),
    dim = 2 * lam + 2 ∧ 2 < dim ∧
      0 ∈ G.vertices ∧ 1 ∈ G.vertices ∧ z ∈ G.vertices ∧
      z ≠ 0 ∧ z ≠ 1 →
      (G.integralConvergent lam dim ↔
        (InfraredFinite G z dim ∧ UltravioletFinite G z dim))

end Audit.A3410s6
