import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10758s1

open Finset SimpleGraph

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Set (Fin n)) (w : Fin n),
    G.Connected → G.IsBipartiteWith A B → w ∈ A →
    2 ≤ G.maxDegree → G.degree w = G.maxDegree →
    ∀ v ∈ G.neighborFinset w,
      (1 : ℝ) / ((G.maxDegree : ℝ) * G.degree v) =
        ∑ _u ∈ (G.neighborFinset v).filter (fun u => G.dist w u = 2),
          (1 : ℝ) / ((G.maxDegree : ℝ) * G.degree v * ((G.degree v : ℝ) - 1))

end Audit.A10758s1
