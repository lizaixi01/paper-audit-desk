import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7661

def claim_8 : Prop :=
  ∀ (K : ℕ → ℝ) (N0 E0 : ℝ),
    (∀ k : ℕ, K (k+1) = 2 * K k - N0/3 + (((5 : ℝ) * (3:ℝ)^k + 1)/6) * E0) →
    (∀ k : ℕ, K (k+1) = (2^(k+1) : ℝ) * K 0 + ((1 - (2^(k+1) : ℝ))/3) * N0 +
      (((5 * (3^(k+1) : ℝ)) - (2^(k+3) : ℝ) - 1)/6) * E0)

theorem prove_claim_8 : claim_8 := by
  intro K N0 E0 hrec
  have h : ∀ k : ℕ, K k = (2:ℝ)^k * K 0 + ((1 - (2:ℝ)^k)/3) * N0 +
      ((5 * (3:ℝ)^k - (2:ℝ)^(k+2) - 1)/6) * E0 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        have h2 : (2:ℝ)^(k+1) = 2 * 2^k := by rw [pow_succ]; ring
        have h2' : (2:ℝ)^(k+2) = 4 * 2^k := by rw [pow_succ, h2]; ring
        have h3 : (3:ℝ)^(k+1) = 3 * 3^k := by rw [pow_succ]; ring
        rw [hrec k, ih, h2, h2', h3]
        field_simp
        ring
  intro k
  have hk : (k+1)+2 = k+3 := by omega
  simpa only [hk] using h (k+1)

end Audit.A7661
