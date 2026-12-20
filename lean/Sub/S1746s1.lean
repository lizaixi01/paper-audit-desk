import Mathlib
import Audit.A1746
import Audit.A1746s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1746s1

open scoped BigOperators

theorem solution : Audit.A1746.claim_1 ↔ Audit.A1746s1.claim_1 := by
  unfold Audit.A1746.claim_1 Audit.A1746s1.claim_1
  have hm {k : ℕ} (es : List (Fin k × Fin k)) (j : ℕ) : Audit.A1746.matchingList es j = Audit.A1746s1.chooseMatching es j := by
    induction es generalizing j with
    | nil => cases j <;> rfl
    | cons e es ih =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [Audit.A1746.matchingList, Audit.A1746s1.chooseMatching, ih]
        rfl
  simp only [Audit.A1746.simpleAdj, Audit.A1746s1.looplessSymmetric, Audit.A1746.isBipartite, Audit.A1746s1.twoColor, Audit.A1746.matchingPolynomial, Audit.A1746s1.rightHand, Audit.A1746.matchingWeight, Audit.A1746s1.coeffWeight, Audit.A1746.graphEdgeList, Audit.A1746s1.edgePairs, hm, Audit.A1746.adjacencyMat, Audit.A1746s1.adjacency]
  rfl

end Sub.S1746s1
