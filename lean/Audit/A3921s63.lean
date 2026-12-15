import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3921s63

noncomputable def ω₀ : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

noncomputable def expSeries (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => a ^ n / (Nat.factorial n : ℂ)

noncomputable def lehmerEulerSeries : PowerSeries ℂ :=
  PowerSeries.C (3 : ℂ) *
    Ring.inverse (expSeries 1 + expSeries ω₀ + expSeries (ω₀ ^ 2))

noncomputable def W (n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ) * PowerSeries.coeff n lehmerEulerSeries

noncomputable def ζ₀ (r : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ))

noncomputable def genLehmerEulerSeries (r α : ℕ) : PowerSeries ℂ :=
  (PowerSeries.C (r : ℂ) *
    Ring.inverse (∑ j ∈ Finset.range r, expSeries (ζ₀ r ^ j))) ^ α

noncomputable def Wgen (r α n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ) * PowerSeries.coeff n (genLehmerEulerSeries r α)

def claim_1 : Prop := ∀ n : ℕ, W n = Wgen 1 1 n

end Audit.A3921s63
