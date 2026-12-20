import Audit.A5549
import Audit.A5549s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8709

open Audit.A5549 Audit.A5549s1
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

private theorem resid26 {Q : Type} [Qnt Q] (q r : Q) :
    qi q r = sSup {u : Q | q * u ≤ r} := by
  unfold qi
  congr 1
  exact Set.ext fun u => show u * q ≤ r ↔ q * u ≤ r by rw [mul_comm]

theorem solution : Audit.A5549.claim_1 ↔ Audit.A5549s1.claim_1 := by
  constructor
  · intro H Q inst m k h p q r
    let : Qnt Q := make26 m k h
    have he := H Q p q r
    rw [resid26] at he
    exact he
  · intro H Q inst p q r
    rw [resid26]
    exact H Q _ _ (recover26 Q) p q r

end Sub.S8709
