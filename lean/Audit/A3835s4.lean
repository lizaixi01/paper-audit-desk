import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s4

open Finset Matrix SimpleGraph

noncomputable def rootSum (n r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Icc 2 r, ((j : ℝ) - 1) *
    (Nat.card {s : Finset (Fin n) // (turanGraph n r).IsNClique j s} : ℝ) * x ^ (r - j)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n r : ℕ, 0 < r → r ≤ n →
    let values := ((turanGraph n r).isHermitian_adjMatrix ℝ).eigenvalues
    ∃ i : Fin n, (∀ j, values j ≤ values i) ∧
      values i ^ r - rootSum n r (values i) = 0 ∧
      ∀ x : ℝ, x ^ r - rootSum n r x = 0 → x ≤ values i

end Audit.A3835s4
