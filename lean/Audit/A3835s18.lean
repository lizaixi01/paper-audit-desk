import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s18

open scoped Classical in
noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => G.Adj v u)).card

open scoped Classical in
noncomputable def graphSize {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  G.edgeFinset.card

open scoped Classical in
noncomputable def spectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {μ : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ (G.adjMatrix ℝ).mulVec x = μ • x}

def claim_1 : Prop :=
  ∀ (n : ℕ) (_hn : 4 ≤ n) (G : SimpleGraph (Fin n)),
    (Finset.univ.filter (fun v => vertexDegree G v = n - 1)).card = n - 2 →
    (Finset.univ.filter (fun v => vertexDegree G v = n - 2)).card = 2 →
    spectralRadius G - 2 * (graphSize G : ℝ) / (n : ℝ) =
      (Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7) -
        ((n : ℝ) + 1 - 4 / (n : ℝ))) / 2 ∧
    (Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7) -
        ((n : ℝ) + 1 - 4 / (n : ℝ))) / 2 =
      (4 * (n : ℝ) - 8) /
        ((n : ℝ) ^ 2 *
          (Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7) +
            ((n : ℝ) + 1 - 4 / (n : ℝ)))) ∧
    (4 * (n : ℝ) - 8) /
        ((n : ℝ) ^ 2 *
          (Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7) +
            ((n : ℝ) + 1 - 4 / (n : ℝ)))) >
      (4 * (n : ℝ) - 8) /
        ((n : ℝ) ^ 2 *
          ((n : ℝ) + 1 + ((n : ℝ) + 1 - 4 / (n : ℝ)))) ∧
    (4 * (n : ℝ) - 8) /
        ((n : ℝ) ^ 2 *
          ((n : ℝ) + 1 + ((n : ℝ) + 1 - 4 / (n : ℝ)))) ≥
      (2 * (n : ℝ) - 4) /
        ((n : ℝ) * ((n : ℝ) ^ 2 + (n : ℝ) - 2)) ∧
    (2 * (n : ℝ) - 4) /
        ((n : ℝ) * ((n : ℝ) ^ 2 + (n : ℝ) - 2)) ≥
      1 / ((n : ℝ) ^ 2 + (n : ℝ) - 2) ∧
    1 / ((n : ℝ) ^ 2 + (n : ℝ) - 2) =
      1 / (2 * (graphSize G : ℝ) + 2 * (n : ℝ))

end Audit.A3835s18
