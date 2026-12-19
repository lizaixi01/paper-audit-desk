import Mathlib
import Audit.A2883
import Audit.A2883s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2883s9

set_option maxHeartbeats 100000 in
theorem binom_eq (n k : ℤ) : Audit.A2883.intBin n k = Audit.A2883s9.gBinom n k := by
  unfold Audit.A2883.intBin Audit.A2883s9.gBinom
  by_cases h : k < 0
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    have hh := Ring.descPochhammer_eq_factorial_smul_choose n k.toNat
    rw [← Polynomial.eval_eq_smeval,descPochhammer_eval_eq_prod_range,nsmul_eq_mul] at hh
    rw [hh,Int.mul_ediv_cancel_left _ (by exact_mod_cast Nat.factorial_ne_zero k.toNat)]

set_option maxHeartbeats 100000 in
theorem pow_eq (m : ℤ) : Audit.A2883.alt m = Audit.A2883s9.negOnePow m := by
  unfold Audit.A2883.alt Audit.A2883s9.negOnePow
  by_cases h : Even m
  · rw [if_pos h,Int.negOnePow_even _ h]
    rfl
  · rw [if_neg h,Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h)]
    rfl

set_option maxHeartbeats 100000 in
theorem block_eq (k : ℤ) (i j : ℕ) : Audit.A2883.blockF k i j = Audit.A2883s9.Fk k i j := by
  unfold Audit.A2883.blockF Audit.A2883.toe Audit.A2883s9.Fk
  by_cases hk : 0 < k
  · rw [if_pos hk,if_pos hk,binom_eq]
  · rw [if_neg hk,if_neg hk]
    by_cases hij : i < j
    · have hp : 0 < (j : ℤ) - i := by omega
      rw [if_pos hp,if_pos hij,pow_eq,binom_eq]
      congr 2 <;> ring
    · have hp : ¬ 0 < (j : ℤ) - i := by omega
      rw [if_neg hp,if_neg hij,pow_eq,binom_eq]
      congr 2 <;> ring

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2883.claim_9 ↔ Audit.A2883s9.claim_1 := by
  unfold Audit.A2883.claim_9 Audit.A2883s9.claim_1
  simp only [block_eq,binom_eq]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨h₁,fun k i j hk hij => h₂ k hk i j hij,h₃,h₄,h₅⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨h₁,fun k hk i j hij => h₂ k i j hk hij,h₃,h₄,h₅⟩

end Sub.S2883s9
