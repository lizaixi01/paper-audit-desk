import Mathlib
import Audit.A2514
import Audit.A2514s5

set_option autoImplicit false

namespace Sub.S2514s5

theorem solution : Audit.A2514.claim_5 ↔ Audit.A2514s5.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A2514.refute_claim_5
  · intro h
    have hm := h 1 Nat.one_pos
    have heq := hm.1.symm.trans hm.2.1
    have hf : Audit.A2514s5.firstSum 1 = 1 := by
      first | decide | norm_num [Audit.A2514s5.firstSum, Finset.sum_Icc_succ_top]
    have hs : Audit.A2514s5.secondSum 1 = -3 / 2 := by
      first | decide | norm_num [Audit.A2514s5.secondSum, Finset.sum_Icc_succ_top]
    rw [hf, hs] at heq
    norm_num at heq

end Sub.S2514s5
