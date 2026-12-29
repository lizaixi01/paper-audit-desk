import Mathlib
import Audit.A3450
import Audit.A3450s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s20

theorem solution : Audit.A3450.claim_20 ↔ Audit.A3450s20.claim_1 := by
  constructor
  · intro h X _ _ p q U f hq hp hp' hf hg
    exact h X p q hq hp hp' U f (fun x => ⟨hf x, hg x⟩)
  · intro h X _ _ p q hq hp hp' U f hf
    exact h X p q U f hq hp hp' (fun x => (hf x).1) (fun x => (hf x).2)

end Sub.S3450s20
