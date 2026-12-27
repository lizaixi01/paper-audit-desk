import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s1

noncomputable def q : RatFunc ℚ := RatFunc.X

noncomputable def H (n : ℕ) : RatFunc ℚ :=
  Finset.prod (Finset.Icc 1 n) (fun i : ℕ => (1 + q ^ i) / (1 - q ^ i))

noncomputable def claim_1 : Prop :=
  ∀ n : ℤ, 0 ≤ n →
    Finset.sum (Finset.Icc (-n) n) (fun k : ℤ =>
      ((4 * (-q) ^ k) / (1 + q ^ k) ^ 2) *
        (H (Int.toNat n)) ^ 2 *
        H (Int.toNat (n + k)) *
        H (Int.toNat (n - k))) = 1

end Audit.A3345s1
