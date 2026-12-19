import Mathlib
import Audit.A1849

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8125

open Audit.A1849

theorem prove_claim_1 : Audit.A1849.claim_1 := by
  intro k _
  dsimp only [edgeChoose]
  ring

end Sub.S8125
