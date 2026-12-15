import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s47

noncomputable def graphSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def claim_1 : Prop :=
  ∀ (n k l Δ : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    k ≤ l →
    Fintype.card V = n →
    G.maxDegree = Δ →
    (∀ u v : V, G.Adj u v → Nat.card (G.commonNeighbors u v) ≤ k) →
    (∀ u v : V, u ≠ v → Nat.card (G.commonNeighbors u v) ≤ l) →
    G.Connected →
    graphSpectralRadius G =
      min (Δ : ℝ)
        (((k : ℝ) - (l : ℝ) + 1 +
          Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2) →
    graphSpectralRadius G =
      ((k : ℝ) - (l : ℝ) + 1 +
        Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
    ((k : ℝ) - (l : ℝ) + 1 +
      Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 < (Δ : ℝ) →
    (Δ : ℝ) ^ 2 - (Δ : ℝ) * ((k : ℝ) - (l : ℝ) + 1) > (l : ℝ) * ((n : ℝ) - 1) ∧
    (graphSpectralRadius G) ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) * graphSpectralRadius G -
      ((n : ℝ) - 1) * (l : ℝ) = 0

end Audit.A3835s47
