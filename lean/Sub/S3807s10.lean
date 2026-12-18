import Audit.A3807
import Audit.A3807s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3807s10

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3807.claim_10 ↔ Audit.A3807s10.claim_1 := by
  classical
  unfold Audit.A3807.claim_10 Audit.A3807s10.claim_1
  constructor
  · intro h m f hm hf
    obtain ⟨C,hC,hcard,hvalid⟩ := h m f hm hf
    have he : C = Audit.A3807s10.codeG f := by
      ext u
      rw [hC, Audit.A3807s10.codeG, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _,h⟩,And.right⟩
    rw [← he]
    exact ⟨hcard,hvalid⟩
  · intro h m f hm hf
    obtain ⟨hcard,hvalid⟩ := h m f hm hf
    refine ⟨Audit.A3807s10.codeG f,?_,hcard,hvalid⟩
    intro u
    rw [Audit.A3807s10.codeG, Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨Finset.mem_univ _,h⟩⟩

end Sub.S3807s10
