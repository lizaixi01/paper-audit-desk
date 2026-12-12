import Mathlib
import Audit.A1849
import Audit.A1849s2

set_option autoImplicit false

namespace Sub.S1849s2

theorem solution : Audit.A1849.claim_2 ↔ Audit.A1849s2.claim_1 := by
  have hnat : ¬ Audit.A1849.claim_2 := by
    intro h
    have h10 := h 10 2 (by norm_num) (by norm_num)
    first
    | exact absurd h10 (by decide)
    | norm_num [Audit.A1849.printedDeletionBound, Audit.A1849.printedComparison, Audit.A1849.joinNumerical] at h10
  have hint : ¬ Audit.A1849s2.claim_1 := by
    intro h
    have h10 := h 2 10 (by norm_num) (by norm_num)
    first
    | exact absurd h10 (by decide)
    | norm_num [Audit.A1849s2.binomInt] at h10
  constructor
  · intro h
    exact absurd h hnat
  · intro h
    exact absurd h hint

end Sub.S1849s2
