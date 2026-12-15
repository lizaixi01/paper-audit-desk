import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s51

noncomputable def muGraph {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact sSup {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧
    Matrix.mulVec (Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0) v = x • v}

noncomputable def maxDegG {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact Finset.sup Finset.univ (fun v => G.degree v)

def bookAdj (m : ℕ) (i j : Fin (m + 2)) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
    (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)

def completeBipartiteAdj (l : ℕ) (i j : Fin (l + 3)) : Prop :=
  (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)

def containsBook {n m : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin (m + 2) → Fin n, Function.Injective f ∧
    ∀ i j : Fin (m + 2), bookAdj m i j → G.Adj (f i) (f j)

def containsCompleteBipartite {n l : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin (l + 3) → Fin n, Function.Injective f ∧
    ∀ i j : Fin (l + 3), completeBipartiteAdj l i j → G.Adj (f i) (f j)

def claim_1 : Prop :=
  ∀ (n k l : ℕ) (G : SimpleGraph (Fin n)),
    0 ≤ k → k ≤ l → l ≤ maxDegG G →
    G.Connected →
    ¬ containsBook (m := k + 1) G →
    ¬ containsCompleteBipartite (l := l) G →
    muGraph G ≤ ((k : ℝ) - (l : ℝ) +
      Real.sqrt (((k : ℝ) - (l : ℝ)) ^ 2 + 4 * (maxDegG G : ℝ) +
        4 * (l : ℝ) * ((n : ℝ) - 1))) / 2

end Audit.A3835s51
