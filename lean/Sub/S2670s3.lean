import Audit.A2670
import Audit.A2670s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2670s3

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2670.claim_3 ↔ Audit.A2670s3.claim_1 := by
  unfold Audit.A2670.claim_3 Audit.A2670s3.claim_1
  constructor
  · intro h a b c τ μ u v w ha hb hc ht hm hu hv hw Z Γ X
    exact h a b c ha hb hc τ μ u v w ht hm hu hv hw Z Γ X
  · intro h a b c ha hb hc τ μ u v w ht hm hu hv hw Z Γ
    exact h a b c τ μ u v w ha hb hc ht hm hu hv hw Z Γ

end Sub.S2670s3
