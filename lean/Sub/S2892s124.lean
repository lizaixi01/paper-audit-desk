import Mathlib
import Audit.A2892
import Audit.A2892s124

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s124

theorem solution : Audit.A2892.claim_124 ↔ Audit.A2892s124.claim_1 := by
  constructor
  · intro h
    obtain ⟨-, hsize⟩ := h
    have hle : Audit.A2892.maLiftSize ≤ 100000000000 := by decide
    omega
  · intro h
    obtain ⟨x, y, hx, _, _, hy, _, _, hunique, _⟩ := h
    have hzmem := hunique ⟨0, True, True, True⟩ (by norm_num) trivial
    rcases hzmem with hzz | hzz
    · have hdim := congrArg Audit.A2892s124.Co0Irrep.dim hzz
      change 0 = x.dim at hdim
      omega
    · have hdim := congrArg Audit.A2892s124.Co0Irrep.dim hzz
      change 0 = y.dim at hdim
      omega

end Sub.S2892s124
