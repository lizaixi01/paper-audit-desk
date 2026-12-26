import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3350s6

open scoped BigOperators

def vertexDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℕ :=
  ((Finset.univ : Finset V).filter (fun w : V => G.Adj v w)).card

noncomputable def randicIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) *
    (∑ u : V, ∑ v : V,
      if G.Adj u v then
        1 / Real.sqrt ((vertexDegree G u : ℝ) * (vertexDegree G v : ℝ))
      else 0)

noncomputable def upperBound (n d D : ℕ) : ℝ :=
  (n : ℝ) / 2 -
    ∑ i ∈ Finset.Icc d (D - 1),
      (1 / 2 : ℝ) *
        (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) ^ 2

def minDegreeEq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : Prop :=
  (∀ v : V, d ≤ vertexDegree G v) ∧ ∃ v : V, vertexDegree G v = d

def maxDegreeEq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) : Prop :=
  (∀ v : V, vertexDegree G v ≤ D) ∧ ∃ v : V, vertexDegree G v = D

def connectedGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.Adj u v

def inFamily {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d D : ℕ) : Prop :=
  minDegreeEq G d ∧ maxDegreeEq G D ∧
    ∀ i : ℕ, i ∈ Finset.Icc d (D - 1) →
      ∃! v : V,
        vertexDegree G v = i ∧
          ((Finset.univ : Finset V).filter
            (fun w : V => G.Adj v w ∧ vertexDegree G w = i + 1)).card = 1

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d D : ℕ),
    Fintype.card V = n →
    0 < d →
    0 < D →
    d < D →
    minDegreeEq G d →
    maxDegreeEq G D →
    connectedGraph G →
    randicIndex G = upperBound n d D →
    inFamily G d D

end Audit.A3350s6
