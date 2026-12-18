import Audit.A3394
import Audit.A3394s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3394s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3394.claim_7 ↔ Audit.A3394s7.claim_1 := by
  unfold Audit.A3394.claim_7 Audit.A3394s7.claim_1
  constructor
  · intro h p m k hp ho hm hk hc F _ _ _ hF
    obtain ⟨ha,hb,hd⟩ := h p m k hp ho hm hk hc F hF
    exact ⟨hb,hd,ha.2,ha.1⟩
  · intro h p m k hp ho hm hk hc F _ _ _ hF
    obtain ⟨hb,hd,ha⟩ := h p m k hp ho hm hk hc F hF
    exact ⟨⟨ha.2,ha.1⟩,hb,hd⟩

end Sub.S3394s7
