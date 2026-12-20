import Mathlib
import Audit.A5553
import Audit.A5553s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5553s63

theorem solution : Audit.A5553.claim_63 ↔ Audit.A5553s63.claim_1 := by
  unfold Audit.A5553.claim_63 Audit.A5553s63.claim_1
  have rest (Q I : Type) [CompleteLattice Q] (u : Q) (j : I) :
      (⨆ _i : {i : I // i ≠ j}, u) = ⨆ i : I, ⨆ _ : i ≠ j, u := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      exact (le_iSup (fun _ : i.val ≠ j => u) i.property).trans (le_iSup (fun x : I => ⨆ _ : x ≠ j, u) i.val)
    · refine iSup_le fun i => iSup_le fun hi => ?_
      exact le_iSup (fun _ : {i : I // i ≠ j} => u) ⟨i,hi⟩
  constructor
  · intro h Q lat mul k hQ h1 h2 I p q hj ho j hjp
    let mon : CommMonoid Q :=
      { mul := mul, one := k, mul_assoc := hQ.2.2.2.1, one_mul := hQ.2.1,
        mul_one := fun x => (hQ.2.2.1 x k).trans (hQ.2.1 x), mul_comm := hQ.2.2.1 }
    letI inst : Audit.A5553.Qnt Q :=
      { toCompleteLattice := lat, toCommMonoid := mon, bot_lt_one := hQ.1, mul_sSup := hQ.2.2.2.2 }
    have e := h Q I ⟨h1,h2⟩ p q hj ho j hjp
    rw [Audit.A5553.qPrintedRest, rest] at e
    exact e
  · intro h Q I inst hQ p q hj ho j hjp
    have e := h Q (fun x y : Q => x*y) 1
      ⟨Audit.A5553.Qnt.bot_lt_one, one_mul, mul_comm, mul_assoc, Audit.A5553.Qnt.mul_sSup⟩
      hQ.1 hQ.2 I p q hj ho j hjp
    rw [Audit.A5553.qPrintedRest, rest]
    exact e

end Sub.S5553s63
