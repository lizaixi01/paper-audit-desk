import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s46

def maxDeg (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun v => G.degree v

noncomputable def muSpec (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def ContainsBook (n k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, G.Adj u v ∧ ∃ s : Finset (Fin n), s.card = k + 1 ∧ u ∉ s ∧ v ∉ s ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w

def ContainsK2 (n l : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ ∃ s : Finset (Fin n), s.card = l + 1 ∧ u ∉ s ∧ v ∉ s ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w

def claim_1 : Prop :=
  ∀ (n k l Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    0 ≤ k → k ≤ l → G.Connected → Δ = maxDeg n G →
    ¬ ContainsBook n k G → ¬ ContainsK2 n l G →
    muSpec n G = (Δ : ℝ) →
    (Δ : ℝ) ≤ ((k : ℝ) - (l : ℝ) + 1 + Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
    ((Δ : ℝ) ^ 2 - (Δ : ℝ) * ((k : ℝ) - (l : ℝ) + 1) ≤ (l : ℝ) * ((n : ℝ) - 1)) ∧ ∀ v : Fin n, G.degree v = Δ

end Audit.A3835s46
