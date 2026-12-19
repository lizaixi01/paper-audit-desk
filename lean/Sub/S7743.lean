import Mathlib
import Audit.A1871

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7743

open Audit.A1871

theorem dephasedDet : determinantE 15 (dephasedExponents.map (List.map powersOfRoot)) =
    (-362797056,-604661760) := by
  decide +kernel

theorem normalizedDet : determinantE 15 (normalizedExponents.map (List.map powersOfRoot)) =
    (241864704,-362797056) := by
  decide +kernel

theorem prove_claim_1 : Audit.A1871.claim_1 := by
  unfold claim_1
  rw [dephasedDet, normalizedDet]
  decide +kernel

theorem prove_claim_2 : Audit.A1871.claim_2 := by
  unfold claim_2
  decide +kernel

end Sub.S7743
