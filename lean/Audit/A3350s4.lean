import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3350s4

def graphDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w : V => G.Adj v w)).card

noncomputable def randicIndex {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) * Finset.sum Finset.univ (fun u : V =>
    Finset.sum Finset.univ (fun v : V =>
      if G.Adj u v then
        1 / Real.sqrt ((graphDegree G u : ℝ) * (graphDegree G v : ℝ))
      else 0))

def isConnected {V : Type} (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen G.Adj u v

def HasMinDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  (∀ v : V, d ≤ graphDegree G v) ∧ ∃ v : V, graphDegree G v = d

def HasMaxDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Prop :=
  (∀ v : V, graphDegree G v ≤ D) ∧ ∃ v : V, graphDegree G v = D

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n d D : ℕ),
    0 < d →
    0 < D →
    d < D →
    Fintype.card V = n →
    isConnected G →
    HasMinDegree G d →
    HasMaxDegree G D →
    randicIndex G ≤
      (n : ℝ) / 2 -
        Finset.sum (Finset.Icc d (D - 1)) (fun i : ℕ =>
          (1 / 2 : ℝ) *
            (1 / Real.sqrt (i : ℝ) -
              1 / Real.sqrt ((i : ℝ) + 1)) ^ 2)

end Audit.A3350s4
