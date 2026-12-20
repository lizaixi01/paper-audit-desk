import Audit.A5553
import Audit.A5553s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8710

open Audit.A5553 Audit.A5553s39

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

private def pt26 {Q Y : Type} [Qnt Q] (y : Option Y) : Q :=
  Option.elim y 1 (fun _ => ⊥)

private def ext26 {Q X Y : Type} [Qnt Q] (p : QR Q X (Option Y)) :
    QR Q (Option X) (Option Y) :=
  fun x y => Option.elim x (pt26 y) (fun a => p a y)

private theorem extend26 {Q X Y : Type} [Qnt Q] {p : QR Q X (Option Y)}
    (hp : QArrow p) : QArrow (ext26 p) := by
  obtain ⟨g,hu,hc⟩ := hp
  let b : QR Q (Option Y) (Option X) :=
    fun y x => Option.elim x (pt26 y) (fun a => g y a)
  refine ⟨b,?_,?_⟩
  · intro x x'
    by_cases e : x = x'
    · subst x'
      rw [q_id_self]
      cases x with
      | none =>
        refine le_iSup_of_le (none : Option Y) ?_
        change (1 : Q) ≤ 1 * 1
        rw [one_mul]
      | some a =>
        have h := hu a a
        rw [q_id_self] at h
        exact h
    · rw [q_id_of_ne e]
      exact bot_le
  · intro y z
    refine iSup_le fun x => ?_
    cases x with
    | some a => exact (le_iSup (fun i => p i z * g y i) a).trans (hc y z)
    | none =>
      change (pt26 z : Q) * pt26 y ≤ qId Q _ y z
      cases y <;> cases z <;> simp [pt26, Option.elim, q_id_self, q_mul_bot]

-- If an element annihilates every entry of a left adjoint's row,
-- the unit inequality forces that element to be bottom.
private theorem kill26 {Q X Y : Type} [Qnt Q] {r : QR Q X Y}
    (hr : QArrow r) (x : X) (a : Q) (ha : ∀ y, a * r x y = ⊥) : a = ⊥ := by
  obtain ⟨g,u,_⟩ := (arrows26 r).mp hr
  apply le_bot_iff.mp
  have h := q_mul_le_mul_left a (u x)
  rw [mul_one, q_mul_iSup] at h
  refine h.trans (iSup_le fun y => ?_)
  change a * (g y x * r x y) ≤ ⊥
  rw [mul_comm (g y x), ← mul_assoc, ha, q_bot_mul]

private theorem pointwise26 {Q X Y : Type} [Qnt Q] {p : QR Q X (Option Y)}
    (hp : QArrow p) : QArrow (printedK p) ↔ printedK p = ext26 p := by
  refine ⟨fun hk => ?_,fun he => he.symm ▸ extend26 hp⟩
  have van : ∀ x, p x none = ⊥ := by
    intro x
    obtain ⟨g,u,_,off⟩ := (arrows26 p).mp hp
    have h : g none x = ⊥ := by
      apply kill26 hk (some x)
      intro y
      cases y with
      | none => exact q_mul_bot _
      | some z =>
        change g none x * p x (some z) = ⊥
        rw [mul_comm]
        exact le_bot_iff.mp ((le_iSup (fun i => p i (some z) * g none i) x).trans
          (off none (some z) (by simp)))
    have t := q_mul_le_mul_left (p x none) (u x)
    rw [mul_one,q_mul_iSup] at t
    apply le_bot_iff.mp
    refine t.trans (iSup_le fun z => ?_)
    change p x none * (g z x * p x z) ≤ ⊥
    cases z with
    | none => rw [h,q_bot_mul,q_mul_bot]
    | some z =>
      have v := le_bot_iff.mp ((le_iSup (fun i => p i none * g (some z) i) x).trans
        (off (some z) none (by simp)))
      rw [← mul_assoc,v,q_bot_mul]
  funext x y
  cases x <;> cases y <;> simp [printedK, ext26, pt26, Option.elim, van]

theorem solution : Audit.A5553.claim_39 ↔ Audit.A5553s39.claim_1 := by
  constructor
  · intro H Q inst m k h X Y p hp
    let : Qnt Q := make26 m k h
    have ha := (arrows26 p).mpr hp
    have e := (pointwise26 ha).mp (H Q X Y p ha)
    refine Eq.trans ?_ e
    funext x y
    cases x <;> cases y <;> rfl
  · intro H Q X Y inst p hp
    apply (pointwise26 hp).mpr
    have e := H Q (· * ·) 1 (recover26 Q) X Y p ((arrows26 p).mp hp)
    refine Eq.trans ?_ e
    funext x y
    cases x <;> cases y <;> rfl

end Sub.S8710
