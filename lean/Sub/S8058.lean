import Mathlib
import Audit.A1931

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8058

open Audit.A1931

-- The sixteen even-weight words yield 256 ordered pairs.
-- For each unequal pair, try all five possible omitted nonzero landmarks,
-- then test every adjacency across the resulting two equivalence classes.
theorem prove_claim_1 : Audit.A1931.claim_1 := by
  unfold claim_1
  constructor <;> decide +kernel

-- Here the fifth cyclic landmark (11000) is omitted. Both implications
-- of the predicted equivalence are checked for every pair.
theorem prove_claim_3 : Audit.A1931.claim_3 := by
  unfold claim_3
  decide +kernel

end Sub.S8058
