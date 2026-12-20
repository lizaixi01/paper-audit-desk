import Audit.A5553
import Audit.A5553s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8713

open Audit.A5553 Audit.A5553s63
private abbrev make26 {Q : Type} [CompleteLattice Q] (m : Q → Q → Q) (k : Q)
    (h : quant26 m k) : Qnt Q where
  toCompleteLattice := inferInstance
  mul := m
  one := k
  one_mul := h.2.1
  mul_one := fun x => (h.2.2.1 x k).trans (h.2.1 x)
  mul_comm := h.2.2.1
  mul_assoc := h.2.2.2.1
  bot_lt_one := h.1
  mul_sSup := h.2.2.2.2

private theorem recover26 (Q : Type) [Qnt Q] : quant26 (Q := Q) (· * ·) 1 :=
  ⟨Qnt.bot_lt_one, one_mul, mul_comm, mul_assoc, Qnt.mul_sSup⟩

private theorem rest26 {Q I : Type} [Qnt Q] (p q : I → Q) (j : I) :
    qPrintedRest p q j = ⨆ i : I, ⨆ _ : i ≠ j, p j * q j := by
  apply le_antisymm
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl)
  · exact iSup_le fun i => iSup_le fun h => le_iSup (fun _ : {t : I // t ≠ j} => p j * q j) ⟨i,h⟩

theorem solution : Audit.A5553.claim_63 ↔ Audit.A5553s63.claim_1 := by
  constructor
  · intro H Q inst m k h h₁ h₂ I p q ha hb j hj
    let : Qnt Q := make26 m k h
    have he := H Q I ⟨h₁,h₂⟩ p q ha hb j hj
    rw [rest26] at he
    exact he
  · intro H Q I inst hl p q ha hb j hj
    rw [rest26]
    exact H Q _ _ (recover26 Q) hl.1 hl.2 I p q ha hb j hj

end Sub.S8713
