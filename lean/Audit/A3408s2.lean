import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s2

def claim_1 : Prop :=
∀ (X t t₁ : ℝ) (T0 : Set ℝ) (J : ℕ) (I Jset : Finset ℕ) (g : Finset ℕ → ℕ → ℂ) (f : ℕ → ℂ),
  0 < X → t ∈ T0 → I ⊆ Finset.Icc 1 J →
  ∃ C : ℝ, 0 ≤ C ∧
    ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g Jset n * f n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))))
      - ((X : ℂ) ^ (Complex.I * ((t - t₁ : ℂ))) / (1 + Complex.I * ((t - t₁ : ℂ))))
        * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g Jset n * f n * (n : ℂ) ^ (-(Complex.I * (t₁ : ℂ))))‖
    ≤ C * (X / Real.log X ^ ((1 : ℝ) / 10))

end Audit.A3408s2
