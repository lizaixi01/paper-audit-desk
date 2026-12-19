import Mathlib
import Audit.A1969

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8154

open Audit.A1969

theorem prove_claim_2 : Audit.A1969.claim_2 := by
  unfold claim_2 weight
  refine ⟨?_, by norm_num, ?_⟩
  · intro d p hd hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hp)]
  · intro p hp
    linarith

end Sub.S8154
