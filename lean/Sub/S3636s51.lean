import Audit.A3636
import Audit.A3636s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s51

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3636.claim_51 ↔ Audit.A3636s51.claim_1 := by
  unfold Audit.A3636.claim_51 Audit.A3636s51.claim_1
  constructor
  · intro h I hI hD hn V hV hVD A q p
    obtain ⟨hc,U,W,z,hUW,hWU,hz,hs⟩ := h I V A q p
    exact ⟨hc,⟨U,W,hUW,hWU⟩,z,hz,hs⟩
  · intro h I hI hD hn V hV hVD A q p
    obtain ⟨hc,U,z,hz,hs⟩ := h I V A q p
    exact ⟨hc,↑U,↑(U⁻¹),z,U.val_inv,U.inv_val,hz,hs⟩

end Sub.S3636s51
