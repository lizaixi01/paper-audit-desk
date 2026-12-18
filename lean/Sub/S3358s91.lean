import Audit.A3358
import Audit.A3358s91

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3358s91

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3358.claim_91 ↔ Audit.A3358s91.claim_1 := by
  unfold Audit.A3358.claim_91 Audit.A3358s91.claim_1
  constructor
  · intro h n m X r A B C g q p hX hr ⟨hA,hB⟩ hp
    exact h n m X r A B C g q p hX hr ⟨hA.1,hA.2⟩ ⟨hB.1,hB.2⟩ hp
  · intro h n m X r A B C g q p hX hr hA hB hp
    exact h n m X r A B C g q p hX hr ⟨⟨hA.ne,hA.gram⟩,⟨hB.ne,hB.gram⟩⟩ hp

end Sub.S3358s91
