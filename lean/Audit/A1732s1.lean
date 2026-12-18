import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1732s1

open scoped BigOperators

def graphDegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  Fintype.card { w : V // G.Adj v w }

def maxDegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v : V => graphDegree G v)

def alphaAction {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (x : V → ℝ) (u : V) : ℝ :=
  α * (graphDegree G u : ℝ) * x u +
    (1 - α) * ∑ v : V, if G.Adj u v then x v else 0

noncomputable def alphaSpectralRadius {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : V → ℝ,
    (∑ u : V, (x u) ^ 2) = 1 ∧
    r = ∑ u : V, x u * alphaAction G α x u }

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    2 ≤ maxDegree T →
    ∀ α : ℝ,
      0 ≤ α →
      α ≤ 1 →
      alphaSpectralRadius T α <
        α * (maxDegree T : ℝ) + 2 * (1 - α) * Real.sqrt ((maxDegree T : ℝ) - 1)

end Audit.A1732s1
