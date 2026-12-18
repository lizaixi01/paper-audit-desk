import Mathlib
import Audit.A3538
import Audit.A3538s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s8

private theorem len_agrees (n : ℕ) : Audit.A3538s8.L n = Audit.A3538.decLen n := by
  unfold Audit.A3538s8.L Audit.A3538.decLen
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl,Nat.digits_zero]
    rfl
  · have hb : (1 : ℕ) < 10 := Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_add_right 2 8)
    rw [ite_eq_right hn,Nat.length_digits 10 n hb hn]

private theorem v_agrees (n : ℕ) : Audit.A3538s8.v n = Audit.A3538.vFun n := by
  unfold Audit.A3538s8.v Audit.A3538.vFun Finsupp.sum
  apply Finset.sum_congr rfl
  intro p hp
  change p + (if n.factorization p = 1 then 0 else n.factorization p) =
    p + (if 1 < n.factorization p then n.factorization p else 0)
  by_cases h : n.factorization p = 1
  · rw [h, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl 1)]
  · have hp0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have ht : 1 < n.factorization p := lt_of_le_of_ne (Nat.pos_of_ne_zero hp0) (fun e => h e.symm)
    rw [ite_eq_right h, ite_eq_left ht]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3538.claim_8 ↔ Audit.A3538s8.claim_1 := by
  constructor
  · intro h n hn
    rw [v_agrees,len_agrees,len_agrees]
    exact h n hn
  · intro h n hn
    have h' := h n hn
    rw [v_agrees,len_agrees,len_agrees] at h'
    exact h'

end Sub.S3538s8
