import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s21

noncomputable def spectralRadiusMax (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n →
    (Finset.univ.filter (fun v => G.degree v = n - 2)).card = n - 2 →
    (Finset.univ.filter (fun v => G.degree v = n - 1)).card = 2 →
    let m : ℝ := (G.edgeFinset.card : ℝ)
    let μ : ℝ := spectralRadiusMax n G
    let N : ℝ := (n : ℝ)
    let s : ℝ := Real.sqrt (N ^ 2 - 2 * N + 9)
    let c : ℝ := N - 1 + 4 / N
    μ - 2 * m / N = (s - c) / 2 ∧
    (s - c) / 2 = (4 * N - 8) / (N ^ 2 * (s + c)) ∧
    (4 * N - 8) / (N ^ 2 * (s + c)) > (4 * N - 8) / (N ^ 2 * (N + 1 + c)) ∧
    (4 * N - 8) / (N ^ 2 * (N + 1 + c)) = (2 * N - 4) / (N * (N ^ 2 + 2)) ∧
    (2 * N - 4) / (N * (N ^ 2 + 2)) ≥ 1 / (N ^ 2 + 2) ∧
    1 / (N ^ 2 + 2) = 1 / (2 * m + 2 * N)

end Audit.A3835s21
