import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s25

def paperMaxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.sup Finset.univ fun v => G.degree v

def paperMinDegree {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  Finset.min' (Finset.image (fun v => G.degree v) Finset.univ)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

def paperIsIrregular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v : V, G.degree u ≠ G.degree v

def paperIsSubregular {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  paperMaxDegree G - paperMinDegree G = 1 ∧
    ∃ v : V, ∀ u w : V, u ≠ v → w ≠ v → G.degree u = G.degree w

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    4 ≤ Fintype.card V →
    paperIsIrregular G →
    paperIsSubregular G →
    ((∃! v : V, G.degree v = paperMaxDegree G) ∨
      (∃! v : V, G.degree v = paperMinDegree G)) ∧
      1 ≤ paperMinDegree G ∧
      (Fintype.card V : ℝ) / 2 < (G.edgeFinset.card : ℝ)

end Audit.A3770s25
