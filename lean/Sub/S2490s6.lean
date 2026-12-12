import Mathlib
import Audit.A2490
import Audit.A2490s6

set_option autoImplicit false

namespace Sub.S2490s6

theorem solution : Audit.A2490.claim_6 ↔ Audit.A2490s6.claim_1 := by
  have h6 : ¬Audit.A2490.claim_6 := Audit.A2490.refute_claim_6
  have h1 : ¬Audit.A2490s6.claim_1 := by
    intro h
    have a := h 2 0 2 0 (by norm_num) (by norm_num) (by norm_num)
    norm_num [Audit.A2490s6.frobEulerPolyOrder, Audit.A2490s6.eulerNumOrder,
      Audit.A2490s6.frobEulerNum, Audit.A2490s6.stirling2Nat,
      Audit.A2490s6.compInvSum, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.factorial] at a
  constructor
  · intro hh
    exact (h6 hh).elim
  · intro hh
    exact (h1 hh).elim

end Sub.S2490s6
