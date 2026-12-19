import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s25

noncomputable def maxDeg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v => G.degree v)

noncomputable def minDeg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun v => G.degree v)

noncomputable def graphSize {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

def isSubregular {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (maxDeg G - minDeg G = 1) ∧ (∃ c : ℕ, ∃ v0 : V, ∀ v : V, v ≠ v0 → G.degree v = c)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ Fintype.card V →
    (¬ ∀ u v : V, G.degree u = G.degree v) →
    isSubregular G →
    ((∃! v : V, G.degree v = maxDeg G) ∨ (∃! v : V, G.degree v = minDeg G)) ∧
    1 ≤ minDeg G ∧
    (Fintype.card V : ℝ) / 2 < (graphSize G : ℝ)

end Audit.A3835s25
