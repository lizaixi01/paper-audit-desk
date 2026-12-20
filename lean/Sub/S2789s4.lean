import Mathlib
import Audit.A2789
import Audit.A2789s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2789s4

open scoped BigOperators

theorem solution : Audit.A2789.claim_4 ↔ Audit.A2789s4.claim_1 := by
  unfold Audit.A2789.claim_4 Audit.A2789s4.claim_1
  unfold Audit.A2789.IsGradedMonomialSeq Audit.A2789.IsMonomialIdeal Audit.A2789.newtonPolySeq Audit.A2789.newtonPolyIdeal Audit.A2789.expToReal Audit.A2789.exampleP Audit.A2789.valMonomialSeq Audit.A2789.valMonomialIdeal Audit.A2789.valMonomialPoly Audit.A2789.innerProd Audit.A2789s4.graded Audit.A2789s4.monomialIdeal Audit.A2789s4.newtonBody Audit.A2789s4.newtonIdeal Audit.A2789s4.exponentPoint Audit.A2789s4.gradedVal Audit.A2789s4.idealVal Audit.A2789s4.polynomialVal
  rfl

end Sub.S2789s4
