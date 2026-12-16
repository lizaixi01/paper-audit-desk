import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s35

noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

noncomputable def adjHerm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : (adjMat G).IsHermitian := by
  ext i j
  by_cases h : G.Adj i j
  · have h2 : G.Adj j i := h.symm
    simp [adjMat, Matrix.conjTranspose_apply, h, h2]
  · have h2 : ¬ G.Adj j i := fun hh => h hh.symm
    simp [adjMat, Matrix.conjTranspose_apply, h, h2]

noncomputable def muVal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  if h : 0 < n then (adjHerm G).eigenvalues ⟨0, h⟩ else 0

def degVal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v => G.Adj u v)).card

def sizeVal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)).card

noncomputable def Bmat (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, ((k : ℝ) - 1) / ((n : ℝ) - 1)], ![(k : ℝ) - 1, (k : ℝ) - ((k : ℝ) - 1) / ((n : ℝ) - 1)]]

noncomputable def cVal (n k : ℕ) : ℝ :=
  (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) * ((k : ℝ) + 2))

noncomputable def Pval (n k : ℕ) (x : ℝ) : ℝ :=
  (Bmat n k).charpoly.eval x

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n →
    2 ≤ k →
    k ≤ n - 2 →
    (∃ u : Fin n, degVal G u = k - 1 ∧ ∀ v : Fin n, v ≠ u → degVal G v = k) →
    Finset.univ.sup (fun v : Fin n => degVal G v) = k →
    2 * (sizeVal G : ℝ) = (n : ℝ) * (k : ℝ) - 1 →
    Pval n k (muVal G) ≥ 0 ∧
    Pval n k (cVal n k) < 0

end Audit.A3835s35
