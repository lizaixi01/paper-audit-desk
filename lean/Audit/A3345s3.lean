import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s3

noncomputable def qvar : RatFunc ℚ := RatFunc.X

noncomputable def hseq : ℕ → RatFunc ℚ :=
  fun n => Finset.prod (Finset.Icc 1 n) (fun i => (1 + qvar ^ i) / (1 - qvar ^ i))

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ,
    (Finset.sum (Finset.Icc 0 n)
        (fun k => (2 * (-(qvar ^ (n + 1))) ^ k / (1 + qvar ^ k)) * hseq k)) ^ 4 *
      (Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ))
        (fun k => (4 * (-qvar) ^ k / (1 + qvar ^ k) ^ 2) *
          (hseq (Int.toNat ((n : ℤ) + k)) / hseq n) *
          (hseq (Int.toNat ((n : ℤ) - k)) / hseq n))) =
    (Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ))
      (fun k => (-qvar) ^ (k ^ 2))) ^ 4

end Audit.A3345s3
