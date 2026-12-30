import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10324s2

open Classical

noncomputable def adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def spectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ Matrix.mulVec (adjMatrix G) v = r • v}

noncomputable def avgDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  2 * (G.edgeFinset.card : ℝ) / (n : ℝ)

def claim_1 : Prop :=
  ∃ c3 : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    (∀ H : SimpleGraph (Fin n), H.Connected →
      spectralRadius H - avgDegree H ≤ spectralRadius G - avgDegree G) →
    ∀ (v : Fin n → ℝ) (x : Fin n),
      Matrix.mulVec (adjMatrix G) v = spectralRadius G • v →
      (∀ u : Fin n, 0 < v u) →
      (∀ u : Fin n, v u ≤ 1) →
      v x = 1 →
      0 ≤ (1 / ((G.neighborFinset x).card : ℝ)) *
            (∑ y ∈ G.neighborFinset x, ((G.degree y : ℝ) - spectralRadius G * v y)) ∧
      (1 / ((G.neighborFinset x).card : ℝ)) *
            (∑ y ∈ G.neighborFinset x, ((G.degree y : ℝ) - spectralRadius G * v y)) ≤
        c3 * Real.sqrt (n : ℝ)

end Audit.A10324s2
