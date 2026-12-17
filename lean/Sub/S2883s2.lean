import Mathlib
import Audit.A2883
import Audit.A2883s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2883s2

set_option maxHeartbeats 100000 in
private theorem binomial_cast (n k : ℤ) :
    (Audit.A2883.intBin n k : ℚ) = Audit.A2883s2.paperBinomial n k := by
  unfold Audit.A2883.intBin Audit.A2883s2.paperBinomial
  by_cases h : 0 ≤ k
  · rw [if_neg (not_lt_of_ge h), if_pos h]
    have factors :
        (∏ t ∈ Finset.range k.toNat, ((n - (t : ℤ) : ℤ) : ℚ)) =
          ((∏ t ∈ Finset.range k.toNat, (n - (t : ℤ)) : ℤ) : ℚ) :=
      (map_prod (Int.castRingHom ℚ) (fun t : ℕ => n - (t : ℤ)) (Finset.range k.toNat)).symm
    have hfac : (k.toNat.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [factors, ← descPochhammer_eval_eq_prod_range, Polynomial.eval_eq_smeval,
      Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, mul_div_cancel_left₀ _ hfac]
  · rw [if_pos (lt_of_not_ge h), if_neg h, Int.cast_zero]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2883.claim_2 ↔ Audit.A2883s2.claim_1 := by
  unfold Audit.A2883.claim_2 Audit.A2883s2.claim_1
  constructor
  · intro first n k
    rw [← binomial_cast n k, ← binomial_cast (n-1) k, ← binomial_cast (n-1) (k-1), ← Int.cast_add]
    exact congrArg (Int.castRingHom ℚ) (first n k)
  · intro second n k
    have h := second n k
    rw [← binomial_cast n k, ← binomial_cast (n-1) k, ← binomial_cast (n-1) (k-1), ← Int.cast_add] at h
    exact Int.cast_injective h

end Sub.S2883s2
