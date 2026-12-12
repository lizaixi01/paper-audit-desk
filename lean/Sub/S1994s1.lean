import Mathlib
import Audit.A1994
import Audit.A1994s1

set_option autoImplicit false

namespace Sub.S1994s1

theorem solution : Audit.A1994.claim_1 ↔ Audit.A1994s1.claim_1 := by
  have hA : ¬ Audit.A1994.claim_1 := by
    intro h
    specialize h (1 : ℤ) (2 : ℚ) (3 : ℚ) (by norm_num) (by norm_num)
    have h2 : Audit.A1994.printedY 2 3 1 = Audit.A1994.tangentY 2 3 :=
      congrArg Prod.snd h
    norm_num [Audit.A1994.printedY, Audit.A1994.tangentY, Audit.A1994.tangentX, Audit.A1994.slope] at h2
  have hS : ¬ Audit.A1994s1.claim_1 := by
    intro h
    specialize h (0 : ℚ) (1 : ℚ) (2 : ℚ) (3 : ℚ) (1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨la, nu, x3, y3, hla, hnu, hx3, hy3, hx3p, hy3p, hcurve, hinf⟩ := h
    have hla2 : la = 2 := by
      rw [hla]
      norm_num
    have hnu2 : nu = -1 := by
      rw [hnu, hla2]
      norm_num
    have hx32 : x3 = 0 := by
      rw [hx3, hla2]
      norm_num
    have hy31 : y3 = 1 := by
      rw [hy3, hla2, hx32, hnu2]
      norm_num
    have hy32 : y3 = -1 := by
      rw [hy3p]
      norm_num
    linarith
  constructor
  · intro h
    exact absurd h hA
  · intro h
    exact absurd h hS

end Sub.S1994s1
