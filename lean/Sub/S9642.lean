import Mathlib
import Audit.A8965

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9642

theorem refute_claim_1 : ¬ Audit.A8965.claim_1 := by
  intro h
  obtain ⟨U, hacyc, hineq⟩ := h 1 (fun _ _ => True)
  have hineq2 : 1 * 1 ≤ (1 + 1) * U.card := by
    simpa [Audit.A8965.paperAuditOutdegree] using hineq
  have hU : U.card ≠ 0 := by
    intro hc
    rw [hc] at hineq2
    norm_num at hineq2
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hU)
  have hx0 : x = 0 := Subsingleton.elim x 0
  subst hx0
  exact hacyc ⟨0, hx⟩ (Relation.TransGen.single trivial)

end Sub.S9642
