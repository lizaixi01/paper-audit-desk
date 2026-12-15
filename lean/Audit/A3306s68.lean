import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s68

noncomputable def lehmerOmega : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

noncomputable def lehmerBase : PowerSeries ℂ :=
  PowerSeries.mk fun m => if 3 ∣ m then (Nat.factorial m : ℂ)⁻¹ else 0

noncomputable def lehmerW (α n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ) * PowerSeries.coeff n ((Ring.inverse lehmerBase) ^ α)

def claim_1 : Prop :=
  ∀ (α : ℕ), 0 < α → ∀ (n : ℕ),
    lehmerW α n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 / 3 : ℂ) ^ k * (Nat.choose (α + n) (n - k) : ℂ) *
          (Nat.choose (α + k - 1) k : ℂ) *
          ∑ i₁ ∈ Finset.range (k + 1), ∑ i₂ ∈ Finset.range (k + 1 - i₁),
            (Nat.factorial k : ℂ) /
              ((Nat.factorial i₁ : ℂ) * (Nat.factorial i₂ : ℂ) *
                (Nat.factorial (k - i₁ - i₂) : ℂ)) *
            ((i₁ : ℂ) + (i₂ : ℂ) * lehmerOmega +
              ((k - i₁ - i₂ : ℕ) : ℂ) * lehmerOmega ^ 2) ^ n

end Audit.A3306s68
