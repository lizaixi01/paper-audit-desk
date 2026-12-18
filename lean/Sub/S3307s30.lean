import Audit.A3307
import Audit.A3307s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s30

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3307.claim_30 ↔ Audit.A3307s30.claim_1 := by
  unfold Audit.A3307.claim_30 Audit.A3307s30.claim_1
  constructor
  · intro h J _ a ha
    obtain ⟨X,hMetric,hCompact,T,f,x,hT,hf,hd,he⟩ := h J a ha
    letI : MetricSpace X := hMetric
    exact ⟨X,hMetric,hCompact,T,hT,(fun j => ⟨f j,hf j⟩),x,hd,he⟩
  · intro h J _ a ha
    obtain ⟨X,hMetric,hCompact,T,hT,f,x,hd,he⟩ := h J a ha
    letI : MetricSpace X := hMetric
    exact ⟨X,hMetric,hCompact,T,(fun j => f j),x,hT,(fun j => (f j).continuous),hd,he⟩

end Sub.S3307s30
