import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s57

open Polynomial SimpleGraph

-- After (6), literal full adjacency characteristic polynomial on the
-- nonempty r-partite range. No cancellation of factors of X.
noncomputable def displayed (n r : ℕ) : ℝ[X] :=
  X ^ r - ∑ s ∈ Finset.Icc 2 r,
    C (((s - 1 : ℕ) : ℝ) * (((turanGraph n r).cliqueFinset s).card : ℝ)) * X ^ (r - s)

def claim_1 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → r ≤ n →
    ((turanGraph n r).adjMatrix ℝ).charpoly = displayed n r

end Audit.A4299s57
