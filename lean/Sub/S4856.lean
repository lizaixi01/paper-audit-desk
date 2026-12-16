import Audit.A4832
import Audit.A4832s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4856

theorem solution : Audit.A4832.claim_13 ↔ Audit.A4832s13.claim_1 := by
  constructor
  · intro h n p q hn hp hd hq hqd bounds
    exact h n q p ⟨hn, ⟨hp, hd, fun r hr rd => (bounds r hr rd).2⟩,
      hq, hqd, fun r hr rd => (bounds r hr rd).1⟩
  · intro h n q p hf
    rcases hf with ⟨hn, ⟨hp, hd, maxp⟩, hq, hqd, minq⟩
    exact h n p q hn hp hd hq hqd (fun r hr rd => ⟨minq r hr rd, maxp r hr rd⟩)

end Sub.S4856
