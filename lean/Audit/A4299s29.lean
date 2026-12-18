import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s29

open Finset Matrix SimpleGraph

noncomputable def topEigenvalue {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  univ.sup' univ_nonempty (G.isHermitian_adjMatrix ℝ).eigenvalues

noncomputable def quotientAt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  let oneVertex := ({u} : Finset V)
  let rest := univ.erase u
  let average (R S : Finset V) := (∑ j ∈ S, ∑ i ∈ R, G.adjMatrix ℝ i j) / S.card
  !![average oneVertex oneVertex, average oneVertex rest; average rest oneVertex, average rest rest]

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (k : ℕ), G.degree u = k + 1 → (∀ v ≠ u, G.degree v = k) →
      let n : ℝ := Fintype.card V
      let m : ℝ := G.edgeFinset.card
      let d : ℝ := k
      let μ := topEigenvalue G
      let c := d + (d + 4) / (n * (d + 3))
      let P := (quotientAt G u).charpoly
      P.eval c < 0 ∧ 0 ≤ P.eval μ ∧
      1 / (n * G.maxDegree + 2 * n) + 2 * m / n < μ ∧ c < μ

end Audit.A4299s29
