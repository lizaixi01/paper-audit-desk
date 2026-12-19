import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3313s77

open SimpleGraph

noncomputable def completeAdjacency (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (completeAdjacency n).charpoly.roots =
      Multiset.cons ((n : ℝ) - 1) (Multiset.replicate (n - 1) 0)

end Audit.A3313s77
