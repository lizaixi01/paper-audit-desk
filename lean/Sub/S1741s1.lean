import Mathlib
import Audit.A1741
import Audit.A1741s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1741s1

open scoped BigOperators

theorem solution : Audit.A1741.claim_1 ↔ Audit.A1741s1.claim_1 := by
  unfold Audit.A1741.claim_1 Audit.A1741s1.claim_1
  unfold Audit.A1741.simpleAdj Audit.A1741.vertexDegree Audit.A1741.monochromaticCopy Audit.A1741s1.validGraph Audit.A1741s1.degree Audit.A1741s1.mono
  rfl

end Sub.S1741s1
