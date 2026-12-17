import Mathlib
import Audit.A2345
import Audit.A2345s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2345s1

open MeasureTheory intervalIntegral

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2345.claim_1 ↔ Audit.A2345s1.claim_1 := by
  unfold Audit.A2345.claim_1 Audit.A2345s1.claim_1
  constructor
  · intro first I f a b q hI ha hb hab hq hf hInt
    exact first I f a b q hI hf ha hb hab hq hInt
  · intro second I f a b q hI hf ha hb hab hq hInt
    exact second I f a b q hI ha hb hab hq hf hInt

end Sub.S2345s1
