import Mathlib
import Audit.A3635
import Audit.A3635s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s21

open scoped BigOperators

theorem solution : Audit.A3635.claim_21 ↔ Audit.A3635s21.claim_1 := by
  unfold Audit.A3635.claim_21 Audit.A3635s21.claim_1
  unfold Audit.A3635.tierE Audit.A3635.lessE Audit.A3635.posUnit Audit.A3635.graphH Audit.A3635.onV Audit.A3635.degE Audit.A3635.nEdges Audit.A3635.chromUpper Audit.A3635s21.hierarchy Audit.A3635s21.small Audit.A3635s21.posUnit Audit.A3635s21.graph Audit.A3635s21.degree Audit.A3635s21.neighborhoodEdges Audit.A3635s21.chromBound
  rfl

end Sub.S3635s21
