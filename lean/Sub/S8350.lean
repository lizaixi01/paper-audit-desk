import Mathlib
import Audit.A2001

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8350

open Audit.A2001

-- arXiv 1201.6656v4, Sums of five primes.
-- Clearing the common decimal scale leaves 87808 versus 87000.
theorem prove_claim_1 : Audit.A2001.claim_1 := by
  change largeCaseStart ≤ gapRatio^3 * evenGoldbachLimit
  calc
    largeCaseStart = 87000 * 10^32 := by norm_num [largeCaseStart]
    _ ≤ 87808 * 10^32 := Nat.mul_le_mul_right _ (by decide)
    _ = gapRatio^3 * evenGoldbachLimit := by norm_num [gapRatio, evenGoldbachLimit]

end Sub.S8350
