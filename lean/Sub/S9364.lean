import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9364

open Audit.A7572

theorem refute_claim_1 : ¬ Audit.A7572.claim_1 := by
  intro h
  obtain ⟨c, hleast, hineq⟩ := h 0 4
  have hadm0 : admissible 0 4 0 := by
    intro m A b Z hcard _hsol
    exfalso
    have hle : Z.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a _ha b _hb
      funext i
      exact Fin.elim0 i
    omega
  have hc0 : c = 0 := Nat.eq_zero_of_le_zero (hleast.2 hadm0)
  subst hc0
  norm_num at hineq

end Sub.S9364
