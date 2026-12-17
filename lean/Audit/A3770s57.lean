import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s57

open Finset Matrix Polynomial SimpleGraph

private noncomputable def cliques (n r j : ℕ) : ℕ :=
  Nat.card {s : Finset (Fin n) // (SimpleGraph.turanGraph n r).IsNClique j s}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < r → r ≤ n → ∀ x : ℝ,
    let graph := SimpleGraph.turanGraph n r
    (graph.adjMatrix ℝ).charpoly.IsRoot x ↔
      x ^ r - (∑ j ∈ Icc 2 r, ((j : ℝ) - 1) * (cliques n r j : ℝ) * x ^ (r - j)) = 0

end Audit.A3770s57
