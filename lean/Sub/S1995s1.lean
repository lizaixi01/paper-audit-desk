import Mathlib
import Audit.A1995
import Audit.A1995s1

set_option autoImplicit false

namespace Sub.S1995s1

theorem solution : Audit.A1995.claim_1 ↔ Audit.A1995s1.claim_1 := by
  have hA : ¬ Audit.A1995.claim_1 := by
    intro h
    have hle := h 15 3 (by norm_num) (by norm_num)
    have e1 : Audit.A1995.joinEdgeCount 15 3 = 40 := by decide
    have e2 : Audit.A1995.printedMaximum 15 3 = 39 := by decide
    rw [e1, e2] at hle
    norm_num at hle
  have hS : ¬ Audit.A1995s1.claim_1 := by
    intro h
    have hcomp := h 4 0 (by norm_num)
    obtain ⟨β, G0, hcard, hext, _hforbidden⟩ := hcomp.2.2.2.2.2
    have hneβ : Nonempty β := by
      by_contra hcon
      haveI : IsEmpty β := not_nonempty_iff.mp hcon
      have h0 : Nat.card β = 0 := by
        have hEq := Nat.card_congr (Equiv.equivOfIsEmpty β (Fin 0))
        simpa using hEq
      rw [h0] at hcard
      norm_num at hcard
    obtain ⟨x⟩ := hneβ
    have hsub : Audit.A1995s1.HasSubgraph G0 (Audit.A1995s1.pathG (2 * 0 + 1)) := by
      refine ⟨fun _ => x, ?_, ?_⟩
      · intro a b _hab
        have ha : a.val = 0 := by
          have hlt := a.isLt
          omega
        have hb : b.val = 0 := by
          have hlt := b.isLt
          omega
        exact Fin.eq_of_val_eq (ha.trans hb.symm)
      · intro a b hab
        have ha : a.val = 0 := by
          have hlt := a.isLt
          omega
        have hb : b.val = 0 := by
          have hlt := b.isLt
          omega
        have heq : a = b := Fin.eq_of_val_eq (ha.trans hb.symm)
        subst heq
        simp [Audit.A1995s1.pathG] at hab
    exact hext.1 hsub
  constructor
  · intro h
    exact absurd h hA
  · intro h
    exact absurd h hS

end Sub.S1995s1
