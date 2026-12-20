import Mathlib
import Audit.A5553
import Audit.A5553s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5553s36

theorem solution : Audit.A5553.claim_36 ↔ Audit.A5553s36.claim_1 := by
  have arrow (Q X Y : Type) [Audit.A5553.Qnt Q] (f : X → Y → Q) :
      Audit.A5553.QArrow f ↔ Audit.A5553s36.map26 (fun x y : Q => x*y) 1 f := by
    unfold Audit.A5553.QArrow Audit.A5553s36.map26
    constructor
    · rintro ⟨g, hu, hc⟩
      refine ⟨g, ?_, ?_, ?_⟩
      · intro x
        have e := hu x x
        rw [Audit.A5553.q_id_self] at e
        exact e
      · intro y
        have e := hc y y
        rw [Audit.A5553.q_id_self] at e
        exact e
      · intro y z h
        have e := hc y z
        rw [Audit.A5553.q_id_of_ne h] at e
        exact e
    · rintro ⟨g, hu, hd, ho⟩
      refine ⟨g, ?_, ?_⟩
      · intro x y
        by_cases e : x=y
        · subst y
          rw [Audit.A5553.q_id_self]
          exact hu x
        · rw [Audit.A5553.q_id_of_ne e]
          exact bot_le
      · intro y z
        by_cases e : y=z
        · subst z
          rw [Audit.A5553.q_id_self]
          exact hd y
        · rw [Audit.A5553.q_id_of_ne e]
          exact ho y z e
  have incl (Q X Y : Type) [Audit.A5553.Qnt Q] (f : X → Y → Q) :
      Audit.A5553.qIncl f = fun x y => Option.elim y ⊥ (f x) := by
    funext x y
    unfold Audit.A5553.qIncl Audit.A5553.qEta
    cases y with
    | none => exact Audit.A5553.q_miss f some x none (fun _ => Option.some_ne_none _)
    | some y => exact Audit.A5553.q_push f some (Option.some_injective Y) x y
  unfold Audit.A5553.claim_36 Audit.A5553s36.claim_1
  constructor
  · intro h Q lat mul k hQ X Y p hp
    let mon : CommMonoid Q :=
      { mul := mul, one := k, mul_assoc := hQ.2.2.2.1, one_mul := hQ.2.1,
        mul_one := fun x => (hQ.2.2.1 x k).trans (hQ.2.1 x), mul_comm := hQ.2.2.1 }
    letI inst : Audit.A5553.Qnt Q :=
      { toCompleteLattice := lat, toCommMonoid := mon, bot_lt_one := hQ.1, mul_sSup := hQ.2.2.2.2 }
    obtain ⟨f, hf, he⟩ := h Q X Y p ((arrow Q X (Option Y) p).mpr hp)
    exact ⟨f, (arrow Q X Y f).mp hf, he.symm.trans (incl Q X Y f)⟩
  · intro h Q X Y inst p hp
    obtain ⟨f,hf,he⟩ := h Q (fun x y : Q => x*y) 1
      ⟨Audit.A5553.Qnt.bot_lt_one, one_mul, mul_comm, mul_assoc, Audit.A5553.Qnt.mul_sSup⟩ X Y p
      ((arrow Q X (Option Y) p).mp hp)
    exact ⟨f, (arrow Q X Y f).mpr hf, (incl Q X Y f).trans he.symm⟩

end Sub.S5553s36
