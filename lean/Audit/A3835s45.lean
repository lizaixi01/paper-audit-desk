import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s45

noncomputable def muVal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧ Matrix.mulVec (G.adjMatrix ℝ) x = r • x}

def HasBook {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, G.Adj u v ∧ ∃ s : Finset (Fin n), s.card = m ∧
    ∀ w ∈ s, w ≠ u ∧ w ≠ v ∧ G.Adj u w ∧ G.Adj v w

def HasK2 {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ ∃ s : Finset (Fin n), s.card = m ∧ a ∉ s ∧ b ∉ s ∧
    ∀ w ∈ s, G.Adj a w ∧ G.Adj b w

def claim_1 : Prop :=
  ∀ (n k l : ℕ) [Nonempty (Fin n)], k ≤ l →
    ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
    ¬ HasBook (k + 1) G → ¬ HasK2 (l + 1) G →
    muVal G = min (G.maxDegree : ℝ)
      (((k : ℝ) - (l : ℝ) + 1 +
        Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2) →
    G.Connected →
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
      Matrix.mulVec (G.adjMatrix ℝ) x = muVal G • x

end Audit.A3835s45
