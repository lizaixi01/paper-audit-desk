import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s33

open SimpleGraph

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ k : ℕ, 1 ≤ k →
      (∃ u : V, G.degree u = k - 1 ∧ ∀ v ≠ u, G.degree v = k) →
      let n : ℝ := Fintype.card V
      let d : ℝ := k
      (-2 / (n * (d + 2)) + (((d + 1) / (d + 2)) ^ 2) / n ^ 2 +
        (d - 1) / (n * (n - 1) * (d + 2))) =
        (-2 * n + 2 * d + 1 + 1 / (d + 2) + (d - 1) / (n - 1)) /
          (n ^ 2 * (d + 2))

end Audit.A3835s33
