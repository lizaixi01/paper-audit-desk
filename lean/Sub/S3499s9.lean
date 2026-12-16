import Mathlib
import Audit.A3499
import Audit.A3499s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3499s9

theorem solution : Audit.A3499.claim_9 ↔ Audit.A3499s9.claim_1 := by
  constructor
  · intro ha
    by_cases hb : Audit.A3499s9.claim_1
    · exact hb
    · have hbounds : 5 ≤ 46 ∧ 46 ≤ 31 :=
        ha 46 (by simp)
      have hcontra : 5 ≤ 46 ∧ 46 ≤ 31 := hbounds
      omega
  · intro hb
    by_cases ha : Audit.A3499.claim_9
    · exact ha
    · let e : Audit.A3499s9.TableEntry :=
        { file := .cereNoNs
          uncompressedSize := 409
          dictionarySize := 33
          parseSize := 77
          reportedPercentage := 27 }
      have he := hb e (by simp [Audit.A3499s9.table3, e])
      have heq := he.1
      norm_num [Audit.A3499s9.percentage, e] at heq

end Sub.S3499s9
