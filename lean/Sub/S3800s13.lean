import Audit.A3800
import Audit.A3800s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3800s13

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3800.claim_13 ↔ Audit.A3800s13.claim_1 := by
  unfold Audit.A3800.claim_13 Audit.A3800.grPrintedMixtureValid Audit.A3800s13.claim_1
  constructor
  · intro h n w P z hs h0 hn hc hp hz
    let G : Audit.A3800.GrGraph n := ⟨w,hs,h0,hn⟩
    obtain ⟨⟨hpos,hsum⟩,hdegree,hApprox⟩ := h n G P z hc hp hz
    exact ⟨hsum,hpos,hdegree,hApprox⟩
  · intro h n G P z hc hp hz
    obtain ⟨hsum,hpos,hdegree,hApprox⟩ :=
      h n G.weight P z G.symmetric G.zeroLoop G.nonnegative hc hp hz
    exact ⟨⟨hpos,hsum⟩,hdegree,hApprox⟩

end Sub.S3800s13
