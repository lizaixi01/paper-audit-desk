import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s50

noncomputable def spectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ := by
  classical
  exact sSup {q : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧
    q = (∑ i, ∑ j, x i * (if G.Adj i j then 1 else 0) * x j) /
      (∑ i, x i * x i)}

noncomputable def graphDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => G.Adj v w)).card

noncomputable def commonNeighborCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card

noncomputable def bookFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Prop := by
  classical
  exact ¬ ∃ u v, G.Adj u v ∧ k + 1 ≤ commonNeighborCount G u v

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k l n : ℕ) (Δ : ℕ) (μ : ℝ),
    n = Fintype.card V →
    1 ≤ n →
    0 ≤ k →
    k ≤ l →
    l ≤ Δ →
    (∀ v, graphDegree G v ≤ Δ) →
    (∃ v, graphDegree G v = Δ) →
    G.Connected →
    bookFree G k →
    G.CliqueFree (l + 2) →
    μ = spectralRadius G →
    μ ≤ min (Δ : ℝ)
      (((k : ℝ) - (l : ℝ) + 1 +
        Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 +
          4 * (l : ℝ) * ((n : ℝ) - 1))) / 2) →
    μ ≤ ((k : ℝ) - (l : ℝ) +
      Real.sqrt (((k : ℝ) - (l : ℝ)) ^ 2 +
        4 * (Δ : ℝ) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2

end Audit.A3835s50
