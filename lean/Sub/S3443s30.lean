import Audit.A3443
import Audit.A3443s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3443s30

theorem code_eq (K F : Type) [Field K] [Field F] [Fintype F] [Algebra K F] (α : Fˣ) (N : ℕ) :
    Audit.A3443.irredCyclicCode K F α N = Audit.A3443s30.code K F α N := by
  unfold Audit.A3443.irredCyclicCode Audit.A3443s30.code
  apply congrArg LinearMap.range
  ext a j
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3443.claim_30 ↔ Audit.A3443s30.claim_1 := by
  unfold Audit.A3443.claim_30 Audit.A3443s30.claim_1
  constructor
  · intro h K F _ _ _ _ _ _ _ hK hF α hα
    have hc := h K F hK hF α hα
    rw [code_eq K F α 121] at hc
    exact ⟨hc.2.2.2,hc.1,hc.2.1,hc.2.2.1⟩
  · intro h K F _ _ _ _ _ _ _ hK hF α hα
    rw [code_eq K F α 121]
    have hc := h K F hK hF α hα
    exact ⟨hc.2.1,hc.2.2.1,hc.2.2.2,hc.1⟩

end Sub.S3443s30
