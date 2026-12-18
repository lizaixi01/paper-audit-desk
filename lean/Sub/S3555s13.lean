import Audit.A3555
import Audit.A3555s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s13

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3555.claim_13 ↔ Audit.A3555s13.claim_1 := by
  unfold Audit.A3555.claim_13 Audit.A3555s13.claim_1
  constructor
  · intro h n hn P hP R hR hIn hExpo
    obtain ⟨hOpen,hDiag,hArc⟩ := h n hn P hP hExpo R hR hIn
    exact ⟨hArc,hOpen,hDiag⟩
  · intro h n hn P hP hExpo R hR hIn
    obtain ⟨hArc,hOpen,hDiag⟩ := h n hn P hP R hR hIn hExpo
    exact ⟨hOpen,hDiag,hArc⟩

end Sub.S3555s13
