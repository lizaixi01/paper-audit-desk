import Audit.A5553
import Audit.A5553s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8708

open Audit.A5553 Audit.A5553s36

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


private theorem arrows26 {Q X Y : Type} [Qnt Q] (f : QR Q X Y) :
    QArrow f ↔ map26 (· * ·) 1 f := by
  constructor
  · rintro ⟨g,hu,hc⟩
    refine ⟨g,?_,?_,?_⟩
    · intro x
      have h := hu x x
      rw [q_id_self] at h
      exact h
    · intro y
      have h := hc y y
      rw [q_id_self] at h
      exact h
    · intro y z hyz
      have h := hc y z
      rw [q_id_of_ne hyz] at h
      exact h
  · rintro ⟨g,hu,hd,ho⟩
    refine ⟨g,?_,?_⟩
    · intro i j
      by_cases h : i = j
      · subst j
        rw [q_id_self]
        exact hu i
      · rw [q_id_of_ne h]
        exact bot_le
    · intro y z
      by_cases h : y = z
      · subst z
        rw [q_id_self]
        exact hd y
      · rw [q_id_of_ne h]
        exact ho y z h

private theorem image26 {Q X Y : Type} [Qnt Q] (g : QR Q X Y) :
    qIncl g = fun x y => Option.elim y ⊥ (g x) := by
  funext x y
  cases y with
  | none => exact q_miss g some x none (fun _ => by simp)
  | some y => exact q_push g some (Option.some_injective _) x y

private theorem fullness26 {Q X Y : Type} [Qnt Q] (p : QR Q X (Option Y)) :
    (∃ g : QR Q X Y, QArrow g ∧ qIncl g = p) ↔
    (∃ g : X → Y → Q, map26 (· * ·) 1 g ∧ p = fun x y => Option.elim y ⊥ (g x)) := by
  apply exists_congr
  intro g
  refine and_congr (arrows26 g) ?_
  rw [image26 g]
  exact eq_comm

theorem solution : Audit.A5553.claim_36 ↔ Audit.A5553s36.claim_1 := by
  constructor
  · intro H Q inst m k h X Y p hp
    let : Qnt Q := make26 m k h
    exact (fullness26 p).mp (H Q X Y p ((arrows26 p).mpr hp))
  · intro H Q X Y inst p hp
    exact (fullness26 p).mpr (H Q (· * ·) 1 (recover26 Q) X Y p ((arrows26 p).mp hp))

end Sub.S8708
