import Mathlib
import Audit.A2527
import Audit.A2527s1

set_option autoImplicit false

namespace Sub.S2527s1

theorem solution : Audit.A2527.claim_1 ↔ Audit.A2527s1.claim_1 := by
  have h1 : ¬ Audit.A2527.claim_1 := Audit.A2527.refute_claim_1
  have h2 : ¬ Audit.A2527s1.claim_1 := by
    intro h
    unfold Audit.A2527s1.claim_1 at h
    obtain ⟨_, hsec⟩ := h
    have he := hsec 1 0 (by norm_num) 0 2 (by norm_num)
    norm_num [Audit.A2527s1.bStarOrd, Audit.A2527s1.bSecondKind,
      Audit.A2527s1.stirlingSecondR, Finset.sum_range_succ] at he
  constructor
  · intro h
    exact absurd h h1
  · intro h
    exact absurd h h2

end Sub.S2527s1
