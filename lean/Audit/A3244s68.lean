import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3244s68

noncomputable def omega : ℂ := (-1 + Complex.sqrt (-3)) / 2

noncomputable def lehmerDenom : PowerSeries ℂ :=
  PowerSeries.mk (fun n => if n % 3 = 0 then (n.factorial : ℂ)⁻¹ else 0)

noncomputable def lehmerEulerHigher (α n : ℕ) : ℂ :=
  (n.factorial : ℂ) * ((lehmerDenom⁻¹ ^ α).coeff n)

noncomputable def lehmerTripleSum (n k : ℕ) : ℂ :=
  ∑ i₁ ∈ Finset.range (k + 1),
    ∑ i₂ ∈ Finset.range (k + 1 - i₁),
      ((k.factorial : ℂ) /
        ((i₁.factorial : ℂ) * (i₂.factorial : ℂ) *
          ((k - i₁ - i₂).factorial : ℂ))) *
      ((i₁ : ℂ) + (i₂ : ℂ) * omega +
        ((k - i₁ - i₂ : ℕ) : ℂ) * omega ^ 2) ^ n

def claim_1 : Prop :=
  ∀ (α n : ℕ), 0 < α →
    lehmerEulerHigher α n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) / 3) ^ k *
          ((Nat.choose (α + n) (n - k) : ℂ) *
            (Nat.choose (α + k - 1) k : ℂ) * lehmerTripleSum n k)

end Audit.A3244s68
