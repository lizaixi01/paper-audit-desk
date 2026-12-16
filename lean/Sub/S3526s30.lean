import Mathlib
import Audit.A3526
import Audit.A3526s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s30

theorem solution : Audit.A3526.claim_30 ↔ Audit.A3526s30.claim_1 := by
  have hphi : ∀ (k i : ℕ) (c : ℝ),
      Audit.A3526.phiApp k i c = Audit.A3526s30.phi k i c := by
    intro k i c
    unfold Audit.A3526.phiApp Audit.A3526s30.phi
    ring
  constructor
  · intro h k i hk hi hik c₁ c₂ hc₁ hc₁₂
    have hik' : i ≤ k - 1 := by omega
    have hanti := h k i hk hi hik'
    have hlt : Audit.A3526.phiApp k i c₂ < Audit.A3526.phiApp k i c₁ :=
      hanti (Set.mem_Ioi.mpr hc₁) (Set.mem_Ioi.mpr (hc₁.trans hc₁₂)) hc₁₂
    rw [hphi, hphi] at hlt
    exact hlt
  · intro h k i hk hi hik
    have hik' : i < k := by omega
    intro c₁ hc₁ c₂ hc₂ h12
    have hlt : Audit.A3526s30.phi k i c₂ < Audit.A3526s30.phi k i c₁ :=
      h k i hk hi hik' c₁ c₂ (Set.mem_Ioi.mp hc₁) h12
    rw [← hphi, ← hphi] at hlt
    exact hlt

end Sub.S3526s30
