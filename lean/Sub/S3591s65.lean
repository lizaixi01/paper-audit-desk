import Audit.A3591
import Audit.A3591s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3591s65

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3591.claim_65 ↔ Audit.A3591s65.claim_1 := by
  unfold Audit.A3591.claim_65 Audit.A3591s65.claim_1
  constructor
  · intro h I _ _ _ X _ _ _ P d hh
    have hc := h I X P d (fun i => (hh i).1) (fun i j => (hh i).2 j)
    exact ⟨hc.2,hc.1⟩
  · intro h I _ _ _ X _ _ _ P d hg hd
    have hc := h I X P d (fun i => ⟨hg i,hd i⟩)
    exact ⟨hc.2,hc.1⟩

end Sub.S3591s65
