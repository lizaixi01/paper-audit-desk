import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3921s68

noncomputable def ω_2501 : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

noncomputable def W_2501 : ℕ → ℂ := fun n =>
  (n.factorial : ℂ) *
    PowerSeries.coeff n
      (Ring.inverse
        (PowerSeries.mk fun m => if 3 ∣ m then 1 / (m.factorial : ℂ) else 0))

def claim_1 : Prop :=
  ∀ (α : ℕ), 1 ≤ α → ∀ (n : ℕ),
    W_2501 n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 / 3 : ℂ) ^ k) *
          ((Nat.choose (α + n) (n - k) : ℂ) * (Nat.choose (α + k - 1) k : ℂ)) *
            (∑ i₁ ∈ Finset.range (k + 1),
              ∑ i₂ ∈ Finset.range (k + 1 - i₁),
                let i₃ := k - i₁ - i₂
                ((k.factorial : ℂ) /
                    ((i₁.factorial : ℂ) * (i₂.factorial : ℂ) * (i₃.factorial : ℂ))) *
                  ((i₁ : ℂ) + (i₂ : ℂ) * ω_2501 + (i₃ : ℂ) * ω_2501 ^ 2) ^ n)

end Audit.A3921s68
