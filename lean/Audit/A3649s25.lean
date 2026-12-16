import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s25

open SimpleGraph

/-- Degree of a vertex. -/
noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- Maximum degree Δ(G). -/
noncomputable def maxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup (Set.range (deg G))

/-- Minimum degree δ(G). -/
noncomputable def minDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (deg G))

/-- Size m(G): the number of edges of G. -/
noncomputable def sizeOf {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard

/-- A graph is subregular if Δ(G) - δ(G) = 1 and all but one vertex
    have the same degree. -/
def subregular {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  maxDeg G - minDeg G = 1 ∧
    ∃ (v : V) (d : ℕ), (∀ w, w ≠ v → deg G w = d) ∧ deg G v ≠ d

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    subregular G →
      1 ≤ minDeg G ∧ 2 * sizeOf G > Fintype.card V

end Audit.A3649s25
