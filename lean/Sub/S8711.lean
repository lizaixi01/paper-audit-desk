import Audit.A5553
import Audit.A5553s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8711

open Audit.A5553 Audit.A5553s23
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

private theorem blocks26 {Q X Y W : Type} [Qnt Q] (f : QR Q X Y) (t : QR Q W W) :
    block26 f t = qsum f t := by
  funext x y
  cases x <;> cases y <;> rfl

-- The right block is independent of both left summands. Even the restricted
-- identity with Z = W determines every entry of its square.
private theorem square26 (H : Audit.A5553s23.claim_1)
    {Q W : Type} [Qnt Q] (t : QR Q W W) : t = qc t t := by
  let f : QR Q Empty Empty := fun _ _ => ⊥
  let g : QR Q Empty W := fun _ _ => ⊥
  have h := H Q _ _ (recover26 Q) Empty Empty W f g t
  rw [blocks26, blocks26, blocks26] at h
  change qsum (qc g f) t = qc (qsum g t) (qsum f t) at h
  rw [qsum_comp] at h
  funext x y
  exact congrFun (congrFun h (.inr x)) (.inr y)

theorem solution : Audit.A5553.claim_23 ↔ Audit.A5553s23.claim_1 := by
  constructor
  · intro H Q inst m k h X Y Z f g t
    let : Qnt Q := make26 m k h
    rw [blocks26, blocks26, blocks26]
    exact H Q X Y Z Z f g t
  · intro H Q X Y Z W inst f g t
    rw [qsum_comp]
    exact congrArg (qsum (qc g f)) (square26 H t)

end Sub.S8711
