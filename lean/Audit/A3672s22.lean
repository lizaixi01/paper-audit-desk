import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s22

noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => @ite ℝ (G.Adj i j) (Classical.propDecidable _) 1 0

noncomputable def adjMat_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjMat G).IsHermitian := by
  ext i j
  have h : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  by_cases hij : G.Adj i j
  · have hji : G.Adj j i := h.mpr hij
    simp [adjMat, hij, hji]
  · have hji : ¬ G.Adj j i := fun hh => hij (h.mp hh)
    simp [adjMat, hij, hji]

noncomputable def graphEnergy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i, |(adjMat_isHermitian G).eigenvalues i|

noncomputable def almostAllGraphs (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  Filter.Tendsto
    (fun n => (Nat.card {G : SimpleGraph (Fin n) // P n G} : ℝ) /
      (Nat.card (SimpleGraph (Fin n)) : ℝ))
    Filter.atTop (nhds 1)

noncomputable def claim_1 : Prop :=
  ∃ e1 e2 e3 e4 e5 : ℕ → ℝ,
    Filter.Tendsto e1 Filter.atTop (nhds 0) ∧
    Filter.Tendsto e2 Filter.atTop (nhds 0) ∧
    Filter.Tendsto e3 Filter.atTop (nhds 0) ∧
    Filter.Tendsto e4 Filter.atTop (nhds 0) ∧
    Filter.Tendsto e5 Filter.atTop (nhds 0) ∧
    almostAllGraphs (fun n G =>
      (1 / 2 + e1 n) * (n : ℝ) ^ (3 / 2 : ℝ) > graphEnergy G ∧
      graphEnergy G > (1 / 2 + e2 n) * (n : ℝ) +
        ((1 / 4 + e3 n) * (n : ℝ) ^ 2) / ((1 + e4 n) * (n : ℝ) ^ (1 / 2 : ℝ)) ∧
      (1 / 2 + e2 n) * (n : ℝ) +
        ((1 / 4 + e3 n) * (n : ℝ) ^ 2) / ((1 + e4 n) * (n : ℝ) ^ (1 / 2 : ℝ)) =
        (1 / 4 + e5 n) * (n : ℝ) ^ (3 / 2 : ℝ))

end Audit.A3672s22
