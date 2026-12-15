import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s65

def PKval (a b : ℕ) (lam : ℝ) : ℝ :=
  (1 + lam) ^ a + (1 + lam) ^ b - 1

def claim_1 : Prop :=
  ∃ fmax : (ℕ → ℚ) → ℝ → ℝ,
    (∀ rho : ℕ → ℚ, ∀ lam : ℝ, 0 < lam →
      (∀ i : ℕ, 0 ≤ rho i) →
      (∃ N : ℕ, ∀ i : ℕ, N < i → rho i = 0) →
      (∀ i : ℕ, rho i = 0) →
      fmax rho lam = (2 : ℝ) ^ ((rho 0 : ℚ) : ℝ)) ∧
    (∀ rho : ℕ → ℚ, ∀ lam : ℝ, ∀ delta Delta : ℕ, 0 < lam →
      (∀ i : ℕ, 0 ≤ rho i) →
      (∃ N : ℕ, ∀ i : ℕ, N < i → rho i = 0) →
      rho delta ≠ 0 →
      (∀ i : ℕ, i < delta → rho i = 0) →
      rho Delta ≠ 0 →
      (∀ i : ℕ, Delta < i → rho i = 0) →
      (delta : ℚ) * rho delta ≤ (Delta : ℚ) * rho Delta →
      fmax rho lam =
        (PKval delta Delta lam) ^ (((rho delta : ℚ) : ℝ) / (Delta : ℝ)) *
          fmax
            (fun i : ℕ => rho i
              - (if i = delta then rho delta else 0)
              - (if i = Delta then ((delta : ℚ) / (Delta : ℚ)) * rho delta else 0))
            lam) ∧
    (∀ rho : ℕ → ℚ, ∀ lam : ℝ, ∀ delta Delta : ℕ, 0 < lam →
      (∀ i : ℕ, 0 ≤ rho i) →
      (∃ N : ℕ, ∀ i : ℕ, N < i → rho i = 0) →
      rho delta ≠ 0 →
      (∀ i : ℕ, i < delta → rho i = 0) →
      rho Delta ≠ 0 →
      (∀ i : ℕ, Delta < i → rho i = 0) →
      (Delta : ℚ) * rho Delta ≤ (delta : ℚ) * rho delta →
      fmax rho lam =
        (PKval delta Delta lam) ^ (((rho Delta : ℚ) : ℝ) / (delta : ℝ)) *
          fmax
            (fun i : ℕ => rho i
              - (if i = delta then ((Delta : ℚ) / (delta : ℚ)) * rho Delta else 0)
              - (if i = Delta then rho Delta else 0))
            lam)

end Audit.A3837s65
