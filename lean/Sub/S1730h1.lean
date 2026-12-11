import Mathlib
import Audit.A1730

set_option autoImplicit false

namespace Sub.S1730h1

theorem solution : ¬ Audit.A1730.claim_1 := by
  intro h
  have hv : Audit.A1730.validLetters [(1, (2 : ℚ))] := by
    intro ax hax
    have hax2 : ax = (1, (2 : ℚ)) := by simpa using hax
    subst hax2
    exact ⟨le_refl 1, by norm_num⟩
  have heq := h ℚ 1 1 1 2 2 [] [] (by norm_num) hv hv
  norm_num [Audit.A1730.harmonicSum, Audit.A1730.rhsPrinted] at heq

end Sub.S1730h1
