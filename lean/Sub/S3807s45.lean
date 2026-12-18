import Audit.A3807
import Audit.A3807s45

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3807s45

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3807.claim_45 ↔ Audit.A3807s45.claim_1 := by
  unfold Audit.A3807.claim_45 Audit.A3807.gclPrintedGateGeneration
    Audit.A3807.gclComplexGateGeneration Audit.A3807.gclRealGateGeneration Audit.A3807s45.claim_1
  constructor
  · intro h n hn
    exact ⟨h.2 n hn,h.1 n hn⟩
  · intro h
    exact ⟨fun n hn => (h n hn).2,fun n hn => (h n hn).1⟩

end Sub.S3807s45
