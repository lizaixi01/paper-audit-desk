import Mathlib
import Audit.A1845

set_option autoImplicit false

namespace Sub.S1845h3

theorem solution : ¬ Audit.A1845.claim_3 := by
  have h12 : ((List.range 12).map (Audit.A1845.eccentricityAt 12 Audit.A1845.lollipopTwelveEight)).sum = 54 := by decide
  have h2 : ((List.range (12 - 8 - 2)).map (Audit.A1845.eccentricityAt (12 - 8 - 2) [(0, 1)])).sum = 2 := by decide
  intro h
  unfold Audit.A1845.claim_3 Audit.A1845.meanEccentricity at h
  rw [h12, h2] at h
  norm_num at h

end Sub.S1845h3
