import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s12

open scoped Matrix

noncomputable def adjacencyMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

noncomputable def spectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (adjacencyMatrix G))

def isSubregular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  G.maxDegree - G.minDegree = 1 ∧
    ∃ v : Fin n, ∀ u : Fin n, ∀ w : Fin n, u ≠ v → w ≠ v → G.degree u = G.degree w

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n →
    (∃ u v : Fin n, G.degree u ≠ G.degree v) →
    ¬ isSubregular G →
    G.maxDegree - G.minDegree = 1 →
    let m : ℝ := (G.edgeFinset.card : ℝ)
    let k : ℝ := ((Finset.univ.filter (fun v : Fin n => G.degree v = G.maxDegree)).card : ℝ)
    let nn : ℝ := (n : ℝ)
    let mu : ℝ := spectralRadius G
    k * (nn - k) / nn ^ 2 > 2 * m / (nn * (m + nn)) + 1 / (4 * (m + nn) ^ 2) →
    mu - 2 * m / nn > 1 / (2 * m + 2 * nn)

end Audit.A3835s12
