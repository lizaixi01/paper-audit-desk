import Audit.A3443
import Audit.A3443s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3443s14

theorem congr_zero (q v : ℤ) : v ≡ 0 [ZMOD q] ↔ q ∣ v := by
  rw [Int.modEq_iff_dvd,zero_sub,dvd_neg]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3443.claim_14 ↔ Audit.A3443s14.claim_1 := by
  unfold Audit.A3443.claim_14 Audit.A3443s14.claim_1
  dsimp only
  constructor
  · intro h p s m N hp hs hm hN hd K F _ _ _ _ _ _ _ hK hF α hα i hi
    obtain ⟨⟨z,hz,hcong⟩,hb⟩ := h p s m N hp hs hm hN hd K F hK hF α hα i hi
    exact ⟨hb,z,hz,(congr_zero _ _).mpr hcong⟩
  · intro h p s m N hp hs hm hN hd K F _ _ _ _ _ _ _ hK hF α hα i hi
    obtain ⟨hb,z,hz,hcong⟩ := h p s m N hp hs hm hN hd K F hK hF α hα i hi
    exact ⟨⟨z,hz,(congr_zero _ _).mp hcong⟩,hb⟩

end Sub.S3443s14
