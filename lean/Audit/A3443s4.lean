import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s4

def claim_1 : Prop :=
 ∀ p l s lam f h r : ℕ, ∀ a b : ℤ, ∀ G : ℕ → ℂ,
  Nat.Prime p → Nat.Prime l → l ≠ 3 → l % 4 = 3 → 0 < lam → 0 < s → 0 < h →
  r = p ^ (f * s) →
  Nat.ModEq (l ^ lam) (p ^ f) 1 →
  (∀ k : ℕ, 0 < k → Nat.ModEq (l ^ lam) (p ^ k) 1 → f ≤ k) →
  f = Nat.totient (l ^ lam) / 2 →
  a ^ 2 + (l : ℤ) * b ^ 2 = 4 * (p : ℤ) ^ h →
  a ≡ -2 * (p : ℤ) ^ ((l - 1 + 2 * h) / 4) [ZMOD (l : ℤ)] →
  ∀ t : ℕ, 1 ≤ t → t ≤ lam →
   G (lam - t) = (-1 : ℂ) ^ (s - 1) * (p : ℂ) ^ (((s : ℤ) * ((f : ℤ) - (h : ℤ) * (l : ℤ) ^ (lam - t)) / 2)) * (((a : ℂ) + (b : ℂ) * Complex.sqrt (-(l : ℂ))) / 2) ^ (s * l ^ (lam - t)) ∧
   G (lam - t) = ((-1 : ℂ) ^ (s - 1) * (p : ℂ) ^ (((s : ℤ) * ((f : ℤ) - (h : ℤ) * (l : ℤ) ^ (lam - t)) / 2))) * ((↑(((((a : ℂ) + (b : ℂ) * Complex.sqrt (-(l : ℂ))) / 2) ^ (s * l ^ (lam - t))).re) : ℂ) + (↑(((((a : ℂ) + (b : ℂ) * Complex.sqrt (-(l : ℂ))) / 2) ^ (s * l ^ (lam - t))).im / Real.sqrt (l : ℝ)) : ℂ) * Complex.sqrt (-(l : ℂ)))

end Audit.A3443s4
