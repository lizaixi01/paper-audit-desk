import Audit.A3636
import Audit.A3636s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s36

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3636.claim_36 ↔ Audit.A3636s36.claim_1 := by
  unfold Audit.A3636.claim_36 Audit.A3636s36.claim_1
  dsimp only
  constructor
  · intro h V E _ _ _ _ A H k hk hg hp hi hr f hf
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ :=
      h V E A H k hk ⟨hg,hp⟩ hi hr f hf
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8.trans h9,h9,h10,h11,h12,h13,h14,h15⟩
  · intro h V E _ _ _ _ A H k hk hg hi hr f hf
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ :=
      h V E A H k hk hg.1 hg.2 hi hr f hf
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8.trans h9.symm,h9,h10,h11,h12,h13,h14,h15⟩

end Sub.S3636s36
