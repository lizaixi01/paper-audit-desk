import Mathlib
import Audit.A5169
import Audit.A5169s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5197

open Audit.A5169 Audit.A5169s1

theorem solution : Audit.A5169.claim_1 ↔ Audit.A5169s1.claim_1 := by
  have laws (L : Type) [Lattice L] (u : L → L → L) : regOp u ↔ opLaws u := by
    constructor
    · rintro ⟨c, a, l, r⟩
      exact ⟨c, a, fun z x y h => l x y z h, fun z x y h => r x y z h⟩
    · rintro ⟨c, a, l, r⟩
      exact ⟨c, a, fun x y z h => l z h, fun x y z h => r z h⟩
  unfold Audit.A5169.claim_1 Audit.A5169s1.claim_1
  simp only [rightIdAt, edgeNorm, Audit.A5169.uniAt, Audit.A5169s1.uniAt, laws, and_comm, and_left_comm, and_assoc]

end Sub.S5197
