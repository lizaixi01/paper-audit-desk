import Mathlib
import Audit.A3306
import Audit.A3306s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s3

open Finset

private theorem storedLength (n : ℕ) :
    (Audit.A3306s3.eulerList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Audit.A3306s3.eulerList, List.length_append, ih, List.length_singleton]

private theorem storedEuler (n : ℕ) (k : ℕ) (hk : k ≤ n) :
    ((Audit.A3306s3.eulerList n)[k]?).getD 0 = Audit.A3306.E2 k := by
  induction n generalizing k with
  | zero =>
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact Audit.A3306.E2_zero.symm
  | succ n ih =>
    by_cases hlt : k < n + 1
    · rw [Audit.A3306s3.eulerList, List.getElem?_append_left (by rw [storedLength]; exact hlt)]
      exact ih k (Nat.le_of_lt_succ hlt)
    · have heq : k = n + 1 := le_antisymm hk (Nat.le_of_not_gt hlt)
      subst k
      rw [Audit.A3306s3.eulerList, List.getElem?_append_right (by rw [storedLength]), storedLength,
          Nat.sub_self]
      change (-∑ i ∈ Finset.range (n + 1), ((2 * (n + 1)).choose (2 * i) : ℤ) *
        ((Audit.A3306s3.eulerList n)[i]?).getD 0) = Audit.A3306.E2 (n + 1)
      rw [Audit.A3306.E2_rec (n := n + 1) (Nat.succ_pos n)]
      apply congrArg Neg.neg
      exact Finset.sum_congr rfl fun i hi => by rw [ih i (Nat.le_of_lt_succ (mem_range.mp hi))]

private theorem euler_agrees (n : ℕ) :
    Audit.A3306s3.eulerNum (2 * n) = Audit.A3306.E (2 * n) := by
  have hd : 2 ∣ 2 * n := dvd_mul_right 2 n
  unfold Audit.A3306s3.eulerNum Audit.A3306.E Audit.A3306.fullL
  rw [Nat.mod_eq_zero_of_dvd hd, if_neg Nat.zero_ne_one, if_pos hd, Nat.mul_div_cancel_left _ two_pos]
  exact storedEuler n n le_rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3306.claim_3 ↔ Audit.A3306s3.claim_1 := by
  constructor
  · intro h n m k
    rw [euler_agrees,euler_agrees]
    exact h n m k
  · intro h n m k
    have h' := h n m k
    rw [euler_agrees,euler_agrees] at h'
    exact h'

end Sub.S3306s3
