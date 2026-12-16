import Mathlib
import Audit.A2892
import Audit.A2892s54

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s54

theorem solution : Audit.A2892.claim_54 ↔ Audit.A2892s54.claim_1 := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h0 : (3 : ℤ) ∣ Audit.A2892.maTF 0 - Audit.A2892.maDelta 0 := h1 0
    have htf0 : Audit.A2892.maTF 0 = 2 := by
      unfold Audit.A2892.maTF Audit.A2892.maFourth Audit.A2892.maConv
        Audit.A2892.maThetaC
      decide
    have hd0 : Audit.A2892.maDelta 0 = 1 := by
      unfold Audit.A2892.maDelta
      decide
    rw [htf0, hd0] at h0
    norm_num at h0
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    have h0 : Audit.A2892s54.theta3FourthPlusTheta4Fourth 0 = 1 := h3.1
    have hs0 : Audit.A2892s54.theta3FourthPlusTheta4Fourth 0 = 2 := by
      unfold Audit.A2892s54.theta3FourthPlusTheta4Fourth Audit.A2892s54.seriesAdd
        Audit.A2892s54.seriesPow Audit.A2892s54.seriesMul
        Audit.A2892s54.classicalTheta3 Audit.A2892s54.classicalTheta4
      decide
    rw [hs0] at h0
    norm_num at h0

end Sub.S2892s54
