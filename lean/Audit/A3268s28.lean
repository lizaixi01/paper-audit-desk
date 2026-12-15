import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3268s28

open Complex intervalIntegral

noncomputable def dgf (lam : ℝ) (s : ℂ) (z : ℂ) : ℂ :=
  z ^ (s - 1) / (1 - z) ^ ((1 / lam : ℝ) : ℂ)

noncomputable def contIntegral (lam : ℝ) (s : ℂ) (δ : ℝ) (R : ℝ) : ℂ :=
  (∫ t in R..δ, dgf lam s (-t) * (-1)) +
    (∫ θ in Real.pi..3 * Real.pi,
      dgf lam s (δ * Complex.exp (Complex.I * θ)) *
        (Complex.I * δ * Complex.exp (Complex.I * θ))) +
    (∫ t in δ..R, dgf lam s (-t) * (-1))

noncomputable def rhsIntegrals (lam : ℝ) (s : ℂ) (δ : ℝ) (R : ℝ) : ℂ :=
  (∫ t in R..δ,
      (t : ℂ) ^ (s - 1) * Complex.exp (-(Complex.I * Real.pi * s)) /
        (1 + (t : ℂ)) ^ ((1 / lam : ℝ) : ℂ)) +
    (∫ θ in (-Real.pi)..Real.pi,
      Complex.I * (R : ℂ) ^ s * Complex.exp (Complex.I * s * θ) /
        (1 - (R : ℂ) * Complex.exp (Complex.I * θ)) ^ ((1 / lam : ℝ) : ℂ)) +
    (∫ t in δ..R,
      (t : ℂ) ^ (s - 1) * Complex.exp (Complex.I * Real.pi * s) /
        (1 + (t : ℂ)) ^ ((1 / lam : ℝ) : ℂ))

def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ s : ℂ, 0 < s.re → s.re < 1 / lam →
      ∀ δ R : ℝ, 0 < δ → δ < 1 → δ < R →
        contIntegral lam s δ R = rhsIntegrals lam s δ R

end Audit.A3268s28
