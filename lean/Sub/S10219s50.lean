import Mathlib
import Audit.A10219
import Audit.A10219s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s50

private theorem rowRank {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    Audit.A10219s50.rowSpanRank M = M.rank := by
  exact (Matrix.rank_eq_finrank_span_row M).symm

theorem solution : Audit.A10219.claim_50 ↔ Audit.A10219s50.claim_1 := by
  constructor
  · intro h r p q A B C D ha hr
    exact h p q r A B C D ha ((rowRank _).symm.trans hr)
  · intro h p q r A B C D ha hr
    exact h r p q A B C D ha ((rowRank _).trans hr)

end Sub.S10219s50
