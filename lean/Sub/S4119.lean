import Mathlib.Tactic.Ring
import Audit.A1834

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4119

open Audit.A1834

theorem prove_claim_1 : Audit.A1834.claim_1 := by
  intro p q k x _ _ _
  unfold quotientCharacteristic printedCubic
  dsimp only [determinantOfThree]
  ring

end Sub.S4119
