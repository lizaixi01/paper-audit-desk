import Mathlib
import Audit.A1746
import Audit.A1746s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1746s2

open scoped BigOperators

theorem solution : Audit.A1746.claim_2 ↔ Audit.A1746s2.claim_1 := by
  unfold Audit.A1746.claim_2 Audit.A1746s2.claim_1
  have hm {k : ℕ} (es : List (Fin k × Fin k)) (j : ℕ) : Audit.A1746.matchingList es j = Audit.A1746s2.chooseMatching es j := by
    induction es generalizing j with
    | nil => cases j <;> rfl
    | cons e es ih =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [Audit.A1746.matchingList, Audit.A1746s2.chooseMatching, ih]
        rfl
  simp only [Audit.A1746.simpleAdj, Audit.A1746s2.looplessSymmetric, Audit.A1746.isBipartite, Audit.A1746s2.twoColor, Audit.A1746.matchingPolynomial, Audit.A1746s2.rightHand, Audit.A1746.matchingWeight, Audit.A1746s2.coeffWeight, Audit.A1746.graphEdgeList, Audit.A1746s2.edgePairs, hm, Audit.A1746.somborMat, Audit.A1746s2.sombor, Audit.A1746.somborSquare, Audit.A1746s2.edgeWeight, Audit.A1746.vertexDegree, Audit.A1746s2.degree]
  rfl

end Sub.S1746s2
