import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s68

noncomputable def om : ℂ := (-1 + Complex.sqrt (-3)) / 2

noncomputable def W (n : ℕ) : ℂ :=
  (deriv^[n] (fun t : ℂ =>
    3 / (Complex.exp t + Complex.exp (om * t) + Complex.exp (om ^ 2 * t)))) 0

def claim_1 : Prop :=
  ∀ (α : ℕ), 1 ≤ α → ∀ n : ℕ,
    W n = ∑ k ∈ Finset.range (n + 1),
      ((-1 / 3 : ℂ) ^ k) * ((Nat.choose (α + n) (n - k) : ℂ)
        * ((Nat.choose (α + k - 1) k : ℂ) *
          ∑ i₁ ∈ Finset.range (k + 1), ∑ i₂ ∈ Finset.range (k + 1 - i₁),
            ((Nat.factorial k : ℂ)
              / ((Nat.factorial i₁ : ℂ) * (Nat.factorial i₂ : ℂ)
                  * (Nat.factorial (k - i₁ - i₂) : ℂ)))
              * ((i₁ : ℂ) + (i₂ : ℂ) * om
                  + ((k - i₁ - i₂ : ℕ) : ℂ) * om ^ 2) ^ n))

end Audit.A3306s68
