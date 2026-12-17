import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s28

open Finset Matrix SimpleGraph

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
      let d : ℝ := k
      let a := (d + 4) / (n * (d + 3))
      let c := d + a
      let P := (quotientAt G u).charpoly
      let z := -3 * n + 2 * d + 6 + 1 / (d + 3) + (d + 1) / (n - 1)
      let limit := 1 / (n ^ 2 * (d + 3)) * (-3 * n + 2 * (n - 2) + 6 + 1 / 4 + 1)
      P.eval c = c * (c - (d - (d + 1) / (n - 1))) - (d + 1) ^ 2 / (n - 1) ∧
      P.eval c = d * a + 1 / n ^ 2 * ((d + 4) / (d + 3)) ^ 2 +
        a * ((d + 1) / (n - 1)) - (d + 1) / (n - 1) ∧
      P.eval c = -3 / (n * (d + 3)) + 1 / n ^ 2 * ((d + 4) / (d + 3)) ^ 2 +
        (d + 1) / (n * (n - 1) * (d + 3)) ∧
      P.eval c = 1 / (n ^ 2 * (d + 3)) * z ∧
      P.eval c ≤ limit ∧ limit < 0

end Audit.A3835s28
