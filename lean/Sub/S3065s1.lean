import Audit.A3065
import Audit.A3065s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3065s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3065.claim_1 ↔ Audit.A3065s1.claim_1 := by
  unfold Audit.A3065.claim_1 Audit.A3065s1.claim_1
  constructor
  · intro h n r1 r2 r3 D
    exact h n r1 r2 r3
      ⟨D.B1,D.B2,D.B3,D.I12,D.J12,D.I13,D.J13,D.I23,D.J23⟩
  · intro h n r1 r2 r3 M
    exact h n r1 r2 r3
      ⟨M.B₁,M.B₂,M.B₃,M.I₁₂,M.J₁₂,M.I₁₃,M.J₁₃,M.I₂₃,M.J₂₃⟩

end Sub.S3065s1
