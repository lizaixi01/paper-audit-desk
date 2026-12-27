import Mathlib
import Audit.A2925
import Audit.A2925s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2925s2

open Audit.A2925
open Audit.A2925s2



theorem solution : Audit.A2925.claim_2 ↔ Audit.A2925s2.claim_1 := by
  constructor
  · intro h c a ha
    obtain ⟨p, d, hd, h₁, h₂⟩ := h c a ha
    exact ⟨p, d, hd, h₁, by simpa only [add_assoc] using h₁.trans h₂⟩
  · intro h c a ha
    obtain ⟨p, d, hd, h₁, h₂⟩ := h c a ha
    exact ⟨p, d, hd, h₁, by simpa only [add_assoc] using h₁.symm.trans h₂⟩

end Sub.S2925s2
