import Mathlib
import Audit.A1870

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7801

open Audit.A1870

theorem prove_claim_2 : Audit.A1870.claim_2 := by
  unfold claim_2
  decide +kernel

end Sub.S7801
