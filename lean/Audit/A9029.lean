import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9029

noncomputable def fallingChoosePoly (p : Polynomial ℚ) (d : ℕ) : Polynomial ℚ :=
  (∏ i ∈ Finset.range d, (p - Polynomial.C (i : ℚ))) / Polynomial.C (d.factorial : ℚ)

noncomputable def uniformEhrhartPoly (k n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (((-1 : ℚ) ^ j) * (Nat.choose n j : ℚ)) *
      fallingChoosePoly ((Polynomial.X + Polynomial.C (1 : ℚ)) * Polynomial.C ((k - j : ℕ) : ℚ) +
        Polynomial.C ((n - k : ℕ) : ℚ) - Polynomial.C (1 : ℚ)) (n - 1)

def claim_1 : Prop :=
  ∀ n k m : ℕ, 3 ≤ k → 2 * k ≤ n →
    (uniformEhrhartPoly 2 n).coeff m ≤ (uniformEhrhartPoly k n).coeff m

end Audit.A9029
