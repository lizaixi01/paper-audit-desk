import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s27

open Finset Matrix SimpleGraph

noncomputable def topEigenvalue {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  univ.sup' univ_nonempty (G.isHermitian_adjMatrix ℝ).eigenvalues

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ k : ℕ,
      (∃ u : V, G.degree u = k + 1 ∧ ∀ v ≠ u, G.degree v = k) →
      let n : ℝ := Fintype.card V
      let d : ℝ := k
      let m : ℝ := G.edgeFinset.card
      let c := d + (d + 4) / (n * (d + 3))
      2 * m = n * d + 1 ∧
      (n * d + 1) / n + 1 / (n * (d + 3)) = c ∧
      (1 / (n * G.maxDegree + 2 * n) + 2 * m / n < topEigenvalue G ↔ c < topEigenvalue G) ∧
      1 ≤ d ∧ d ≤ n - 2

end Audit.A4299s27
