import Audit.A4478
import Audit.A4478s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4717

theorem solution : Audit.A4478.claim_1 ↔ Audit.A4478s1.claim_1 := by
  constructor
  · intro h n u w e
    exact ⟨(∑ i, (u i - (0:ℝ))^2) - (∑ i, (w i - (0:ℝ))^2),fun z => h n u w e z 0⟩
  · intro h n u w e z₁ z₂
    obtain ⟨c,k⟩ := h n u w e
    exact (k z₁).trans (k z₂).symm

end Sub.S4717
