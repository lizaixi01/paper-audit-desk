import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s55

def eigenValue {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) : Prop :=
  ∃ x : V → ℝ, x ≠ 0 ∧
    ∀ v : V, ∑ u : V, (if G.Adj v u then (1 : ℝ) else 0) * x u = μ * x v

noncomputable def muG {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {μ : ℝ | eigenValue G μ}

def commonN {V : Type*} (G : SimpleGraph V) (u v : V) : Set V :=
  {w : V | G.Adj u w ∧ G.Adj v w}

def claim_1 : Prop :=
  ∀ (k l n : ℕ), k ≤ l →
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected →
        (∀ u v : V, G.Adj u v → (commonN G u v).ncard ≤ k) →
        (∀ u v : V, u ≠ v → (commonN G u v).ncard ≤ l) →
        muG G =
          (((k : ℝ) - (l : ℝ) + 1) +
            √((((k : ℝ) - (l : ℝ) + 1) ^ 2) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
        ((((k : ℝ) - (l : ℝ) + 1) +
            √((((k : ℝ) - (l : ℝ) + 1) ^ 2) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2
            < (G.maxDegree : ℝ)) →
        ∀ u v : V, u ≠ v →
          (if G.Adj u v then (commonN G u v).ncard = k
            else (commonN G u v).ncard = l)

end Audit.A3835s55
