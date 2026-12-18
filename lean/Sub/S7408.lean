import Mathlib
import Audit.A6047

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7408

theorem solution : Audit.A6047.claim_2 := by
  intro n L hn hL x μd M hAdm
  refine ⟨1, by norm_num, -1, ?_⟩
  intro h
  exact absurd h.1 (by norm_num)

end Sub.S7408
