import Mathlib
import Audit.A9212

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9663

theorem refute_claim_1 : ¬ Audit.A9212.claim_1 := by
  intro h
  obtain ⟨C, hC0, hC⟩ := h
  have hclog : Nat.clog 2 3 = 2 := by decide
  have h1 := hC 2 1 0 (by norm_num) ∅
    ⟨fun B hB => by simp at hB, fun B hB => by simp at hB⟩ (by simp)
  simp [hclog] at h1

end Sub.S9663
