import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s86

def degreeOf {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((Finset.univ : Finset V).filter (fun w : V => G.Adj v w)).card

def indepCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (((Finset.univ : Finset V).powerset).filter
    (fun S : Finset V =>
      ∀ u : V, u ∈ S → ∀ v : V, v ∈ S → ¬ G.Adj u v)).card

noncomputable def edgeProduct {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∏ S ∈ (((Finset.univ : Finset V).powerset).filter
      (fun S : Finset V =>
        S.card = 2 ∧
          (∃ u : V, u ∈ S ∧ (∃ v : V, v ∈ S ∧ G.Adj u v)))),
    Real.rpow
      (((∑ v ∈ S, 2 ^ degreeOf G v) - 1 : ℕ) : ℝ)
      (1 / (∏ v ∈ S, (degreeOf G v : ℝ)))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, degreeOf G v ≠ 0) →
    (∀ v : V, degreeOf G v ≤ 5) →
    (indepCount G : ℝ) ≤ edgeProduct G

end Audit.A3805s86
