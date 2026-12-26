import Audit.A1864
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9924

theorem solution : Audit.A1864.claim_1 := by
  unfold Audit.A1864.claim_1
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · decide
  · decide
  · decide
  · change [1 - Audit.A1864.binomialTerm (-1 / 2) 0,
      0 - Audit.A1864.binomialTerm (-1 / 2) 1,
      0 - Audit.A1864.binomialTerm (-1 / 2) 2,
      0 - Audit.A1864.binomialTerm (-1 / 2) 3,
      0 - Audit.A1864.binomialTerm (-1 / 2) 4] = [0, 2, 2, 4, 10]
    simp [Audit.A1864.binomialTerm] <;> norm_num
  · change [Audit.A1864.binomialTerm (3 / 2) 0 - Audit.A1864.binomialTerm 1 0,
      Audit.A1864.binomialTerm (3 / 2) 1 - Audit.A1864.binomialTerm 1 1,
      Audit.A1864.binomialTerm (3 / 2) 2 - Audit.A1864.binomialTerm 1 2,
      Audit.A1864.binomialTerm (3 / 2) 3 - Audit.A1864.binomialTerm 1 3,
      Audit.A1864.binomialTerm (3 / 2) 4 - Audit.A1864.binomialTerm 1 4] = [0, 2, 14, 76, 374]
    simp [Audit.A1864.binomialTerm] <;> norm_num
  · change [(15 / 2) * Audit.A1864.binomialTerm (7 / 2) 0 - 8 * Audit.A1864.binomialTerm 3 0 + (1 / 2) * Audit.A1864.binomialTerm (5 / 2) 0,
      (15 / 2) * Audit.A1864.binomialTerm (7 / 2) 1 - 8 * Audit.A1864.binomialTerm 3 1 + (1 / 2) * Audit.A1864.binomialTerm (5 / 2) 1,
      (15 / 2) * Audit.A1864.binomialTerm (7 / 2) 2 - 8 * Audit.A1864.binomialTerm 3 2 + (1 / 2) * Audit.A1864.binomialTerm (5 / 2) 2,
      (15 / 2) * Audit.A1864.binomialTerm (7 / 2) 3 - 8 * Audit.A1864.binomialTerm 3 3 + (1 / 2) * Audit.A1864.binomialTerm (5 / 2) 3,
      (15 / 2) * Audit.A1864.binomialTerm (7 / 2) 4 - 8 * Audit.A1864.binomialTerm 3 4 + (1 / 2) * Audit.A1864.binomialTerm (5 / 2) 4] = [0, 14, 212, 2020, 15480]
    simp [Audit.A1864.binomialTerm] <;> norm_num

end Sub.S9924
