import Audit.A5549
import Audit.A5549s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8712

open Audit.A5549 Audit.A5549s10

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


private theorem sameGraph26 {Q X Y : Type} [Qnt Q] :
    (qg Q (X := X) (Y := Y)) = graph26 (1 : Q) := by
  funext f x y
  unfold qg qId graph26
  by_cases h : f x = y
  · exact (ite_eq_left h).trans (ite_eq_left h.symm).symm
  · exact (ite_eq_right h).trans (ite_eq_right (Ne.symm h)).symm

-- All relations: off the diagonal the unit is automatic.
private theorem adj26 {Q X Y : Type} [Qnt Q] (r : QR Q X Y) :
    (QArrow r ∧ QSymm r) ↔
    ((∀ x, (1 : Q) ≤ ⨆ y, r x y * r x y) ∧
     ∀ y z, (⨆ x, r x z * r x y) ≤ qId Q Y y z) := by
  constructor
  · rintro ⟨har,hs⟩
    obtain ⟨hu,hc⟩ := (q_isSymmetric_iff_adj_op har).mp hs
    refine ⟨fun x => ?_, hc⟩
    have h := hu x x
    rw [q_id_self] at h
    exact h
  · rintro ⟨hd,hc⟩
    have hu : qId Q X ≤ qc (qo r) r := by
      intro i j
      by_cases h : i = j
      · subst j
        rw [q_id_self]
        exact hd i
      · rw [q_id_of_ne h]
        exact bot_le
    have har : QArrow r := ⟨qo r,hu,hc⟩
    exact ⟨har,(q_isSymmetric_iff_adj_op har).mpr ⟨hu,hc⟩⟩

private theorem graphAdj26 {Q X Y : Type} [Qnt Q] (f : X → Y) :
    (QArrow (qg Q f) ∧ QSymm (qg Q f)) ↔
    (let g := graph26 (1 : Q) f
     (∀ x, (1 : Q) ≤ ⨆ y, g x y * g x y) ∧
     ∀ y z, (⨆ x, g x z * g x y) ≤ graph26 (1 : Q) id y z) := by
  have he : qId Q Y = graph26 (1 : Q) (id : Y → Y) :=
    congrFun sameGraph26 id
  rw [adj26, sameGraph26, he]

theorem solution : Audit.A5549.claim_10 ↔ Audit.A5549s10.claim_1 := by
  constructor
  · intro H Q inst m k h X Y
    let : Qnt Q := make26 m k h
    obtain ⟨ha,hj,_⟩ := H Q X Y Y
    rw [sameGraph26] at hj
    exact ⟨fun f => (graphAdj26 f).mp (ha f),hj⟩
  · intro H Q X Y Z inst
    obtain ⟨ha,hj⟩ := H Q (· * ·) 1 (recover26 Q) X Y
    rw [← sameGraph26] at hj
    exact ⟨fun f => (graphAdj26 f).mpr (ha f),hj,q_graph_id Q X,fun g f => q_graph_comp g f⟩

end Sub.S8712
