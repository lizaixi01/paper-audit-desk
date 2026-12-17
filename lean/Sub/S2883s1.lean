import Mathlib
import Audit.A2883
import Audit.A2883s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2883s1

set_option maxHeartbeats 100000 in
private theorem binomial_agrees (n k : ℤ) :
    Audit.A2883.intBin n k = Audit.A2883s1.binomZ n k := by
  unfold Audit.A2883.intBin Audit.A2883s1.binomZ
  by_cases h : 0 ≤ k
  · rw [if_neg (not_lt_of_ge h), dif_pos h, ← descPochhammer_eval_eq_prod_range,
      Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose,
      nsmul_eq_mul, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · rw [if_pos (lt_of_not_ge h), dif_neg h]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2883.claim_1 ↔ Audit.A2883s1.claim_1 := by
  unfold Audit.A2883.claim_1 Audit.A2883s1.claim_1
  constructor
  · intro first n k hn
    rw [← binomial_agrees n k, ← binomial_agrees n (n-k)]
    exact first n k hn
  · intro second n k hn
    rw [binomial_agrees n k, binomial_agrees n (n-k)]
    exact second n k hn

end Sub.S2883s1
