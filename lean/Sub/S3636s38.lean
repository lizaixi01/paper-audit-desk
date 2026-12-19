import Audit.A3636
import Audit.A3636s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s38

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3636.claim_38 ↔ Audit.A3636s38.claim_1 := by
  unfold Audit.A3636.claim_38 Audit.A3636s38.claim_1
  dsimp only
  constructor
  · intro h n hn k hk hdeg
    obtain ⟨hs,hline⟩ := h n hn k hk hdeg
    refine ⟨hs,?_⟩
    intro E _ _ H hi
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hline E H hi
    exact ⟨h1,h2,h3,h4,h5.trans h6,h6,h7,h8,h9,h10,h11,h12⟩
  · intro h n hn k hk hdeg
    obtain ⟨hs,hline⟩ := h n hn k hk hdeg
    refine ⟨hs,?_⟩
    intro E _ _ H hi
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hline E H hi
    exact ⟨h1,h2,h3,h4,h5.trans h6.symm,h6,h7,h8,h9,h10,h11,h12⟩

end Sub.S3636s38
