import Audit.A3528
import Audit.A3528s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s3

theorem distance_graph {V : Type} (X : SimpleGraph V) :
    Audit.A3528s3.secondDistance X = Audit.A3528.distTwoGraph X := by
  ext u v
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3528.claim_3 ↔ Audit.A3528s3.claim_1 := by
  unfold Audit.A3528.claim_3 Audit.A3528s3.claim_1
  constructor
  · intro h m n X c hc
    rw [distance_graph X]
    obtain ⟨c',hcover,hdelta⟩ := h m n c X hc
    exact ⟨c',hdelta,hcover⟩
  · intro h m n c X hc
    obtain ⟨c',hdelta,hcover⟩ := h m n X c hc
    rw [distance_graph X] at hcover
    exact ⟨c',hcover,hdelta⟩

end Sub.S3528s3
