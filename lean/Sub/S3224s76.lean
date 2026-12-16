import Mathlib
import Audit.A3224
import Audit.A3224s76

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3224s76

theorem solution : Audit.A3224.claim_76 ↔ Audit.A3224s76.claim_1 := by
  constructor
  · intro h76
    intro n k hnat
    obtain ⟨hupper, hinner⟩ := hnat
    have hbad := h76 1 1 (by norm_num) (by norm_num) (by norm_num) (by
      intro i hi0 hi1
      omega)
    obtain ⟨hbadl, hbadup⟩ := hbad
    norm_num at hbadl
  · intro h1
    intro n k hn hk hup hinner2
    have hmin : Audit.A3224s76.naturalMinimumSatisfying 0 0 := ⟨by norm_num, by
      intro j hj
      omega⟩
    have hbad := h1 0 0 hmin
    obtain ⟨hbadl, hbadup⟩ := hbad
    norm_num at hbadl

end Sub.S3224s76
