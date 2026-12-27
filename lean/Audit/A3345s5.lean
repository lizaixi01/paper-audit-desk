import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s5

noncomputable def qvar : RatFunc ℚ := RatFunc.X

noncomputable def Hn (n : ℕ) : RatFunc ℚ :=
  Finset.prod (Finset.range n) (fun i => (1 + qvar ^ (i + 1)) / (1 - qvar ^ (i + 1)))

noncomputable def F1 (n : ℕ) (k : ℤ) : RatFunc ℚ :=
  if -((n : ℤ)) ≤ k ∧ k ≤ (n : ℤ) then
    4 * (-qvar) ^ k / (1 + qvar ^ k) ^ 2 * (Hn n) ^ 2 *
      Hn (Int.toNat ((n : ℤ) + k)) * Hn (Int.toNat ((n : ℤ) - k))
  else
    0

noncomputable def G1 (n : ℕ) (k : ℤ) : RatFunc ℚ :=
  if k = -((n : ℤ)) - 1 then
    4 * (-qvar) ^ k * qvar ^ (2 * (n : ℤ) + 2) *
      (1 + qvar ^ (2 * (n : ℤ) + 2)) /
      (((1 - qvar ^ ((n : ℤ) + 1)) ^ 3) * (1 + qvar ^ ((n : ℤ) + 1))) *
      (Hn n) ^ 2 * Hn (2 * n + 1)
  else if -((n : ℤ)) ≤ k ∧ k ≤ (n : ℤ) then
    qvar ^ ((n : ℤ) - k + 1) * (1 + qvar ^ (2 * (n : ℤ) + 2)) *
      (1 + qvar ^ k) ^ 2 * (1 + qvar ^ ((n : ℤ) + k + 1)) /
      (((1 - qvar ^ ((n : ℤ) + 1)) ^ 3) *
        (1 - qvar ^ ((n : ℤ) + k + 1)) *
        (1 + qvar ^ ((n : ℤ) + 1))) * F1 n k
  else
    0

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ k : ℤ,
    -((n : ℤ)) - 1 ≤ k → k ≤ (n : ℤ) + 1 →
      F1 (n + 1) k - F1 n k = G1 n k - G1 n (k - 1)

end Audit.A3345s5
