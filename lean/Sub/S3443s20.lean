import Audit.A3443
import Audit.A3443s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3443s20

theorem code_eq (K F : Type) [Field K] [Field F] [Fintype F] [Algebra K F] (α : Fˣ) (N : ℕ) :
    Audit.A3443.irredCyclicCode K F α N = Audit.A3443s20.code K F α N := by
  unfold Audit.A3443.irredCyclicCode Audit.A3443s20.code
  apply congrArg LinearMap.range
  ext a j
  rfl


set_option maxHeartbeats 100000 in
theorem solution : Audit.A3443.claim_20 ↔ Audit.A3443s20.claim_1 := by
  unfold Audit.A3443.claim_20 Audit.A3443s20.claim_1
  dsimp only
  constructor
  · intro h p s m N hp hs hm hn hd hg hc K F _ _ _ _ _ _ _ hk hf α ha
    have h0 := h p s m N hp hs hm hn hd hg hc K F hk hf α ha
    rw [code_eq K F α N] at h0
    exact ⟨fun h2 => ⟨(h0.2 h2).2.1,(h0.2 h2).2.2,(h0.2 h2).1⟩,
      fun h1 => ⟨(h0.1 h1).2.1,(h0.1 h1).2.2,(h0.1 h1).1⟩⟩
  · intro h p s m N hp hs hm hn hd hg hc K F _ _ _ _ _ _ _ hk hf α ha
    rw [code_eq K F α N]
    have h0 := h p s m N hp hs hm hn hd hg hc K F hk hf α ha
    exact ⟨fun h1 => ⟨(h0.2 h1).2.2,(h0.2 h1).1,(h0.2 h1).2.1⟩,
      fun h2 => ⟨(h0.1 h2).2.2,(h0.1 h2).1,(h0.1 h2).2.1⟩⟩

end Sub.S3443s20
