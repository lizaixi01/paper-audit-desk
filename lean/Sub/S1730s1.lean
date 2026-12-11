import Mathlib
import Audit.A1730
import Audit.A1730s1

set_option autoImplicit false

namespace Sub.S1730s1

theorem solution : Audit.A1730.claim_1 ↔ Audit.A1730s1.claim_1 := by
  have hna : ¬ Audit.A1730.claim_1 := by
    intro h
    have h1 := h ℚ 1 1 1 2 2 [] [] (by norm_num) (by simp [Audit.A1730.validLetters]) (by simp [Audit.A1730.validLetters])
    simp [Audit.A1730.harmonicSum, Audit.A1730.rhsPrinted] at h1 <;> norm_num at h1
  have hnb : ¬ Audit.A1730s1.claim_1 := by
    intro h
    have h1 := h ℚ 1 [] 1 [] 2 [] 2 [] 1 (by norm_num) (by simp) (by norm_num) (by simp) (by norm_num) (by simp) (by norm_num) (by simp) (by simp) (by simp) (by norm_num)
    simp [Audit.A1730s1.Ssum] at h1 <;> norm_num at h1
  constructor
  · intro h
    exact absurd h hna
  · intro h
    exact absurd h hnb

end Sub.S1730s1
