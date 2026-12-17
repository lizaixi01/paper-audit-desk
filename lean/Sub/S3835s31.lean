import Mathlib
import Audit.A3835
import Audit.A3835s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s31

open Finset SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3835.claim_31 ↔ Audit.A3835s31.claim_1 := by
  unfold Audit.A3835.claim_31 Audit.A3835s31.claim_1
    Audit.A3835.exceptional Audit.A3835.cLow
  constructor
  · intro first V _ _ _ G _ hn k hk ⟨u, hu, hrest⟩
    exact first V G hn u k hk ⟨hu, hrest⟩
  · intro second V _ _ _ G _ hn u k hk ⟨hu, hrest⟩
    exact second V G hn k hk ⟨u, hu, hrest⟩

end Sub.S3835s31
