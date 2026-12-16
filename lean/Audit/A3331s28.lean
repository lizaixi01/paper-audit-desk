import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s28

noncomputable def belowContourIntegrand (lam : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (-1) * Complex.exp ((s - 1) * ((Real.log t : ℂ) - Complex.I * Real.pi)) /
    ((1 + t : ℂ) ^ ((lam : ℂ)⁻¹))

noncomputable def aboveContourIntegrand (lam : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (-1) * Complex.exp ((s - 1) * ((Real.log t : ℂ) + Complex.I * Real.pi)) /
    ((1 + t : ℂ) ^ ((lam : ℂ)⁻¹))

noncomputable def circleContourIntegrand (lam : ℝ) (s : ℂ) (δ θ : ℝ) : ℂ :=
  (((δ : ℂ) * Complex.exp (Complex.I * θ)) ^ (s - 1) *
    (Complex.I * δ * Complex.exp (Complex.I * θ))) /
    ((1 - (δ : ℂ) * Complex.exp (Complex.I * θ)) ^ ((lam : ℂ)⁻¹))

noncomputable def contourIntegralC (lam : ℝ) (s : ℂ) (R δ : ℝ) : ℂ :=
  (∫ t in R..δ, belowContourIntegrand lam s t) +
    (∫ θ in (-Real.pi)..Real.pi, circleContourIntegrand lam s δ θ) +
    (∫ t in δ..R, aboveContourIntegrand lam s t)

def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ) (R δ : ℝ),
    0 < lam → lam < 1 → 0 < s.re → s.re < 1 / lam → 0 < δ → δ < 1 → δ < R →
    contourIntegralC lam s R δ =
      (∫ t in R..δ,
        ((t : ℂ) ^ (s - 1) * Complex.exp (-Complex.I * Real.pi * s)) /
          ((1 + t : ℂ) ^ ((lam : ℂ)⁻¹))) +
      (∫ θ in (-Real.pi)..Real.pi,
        (Complex.I * (R : ℂ) ^ s * Complex.exp (Complex.I * s * θ)) /
          ((1 - (R : ℂ) * Complex.exp (Complex.I * θ)) ^ ((lam : ℂ)⁻¹))) +
      (∫ t in δ..R,
        ((t : ℂ) ^ (s - 1) * Complex.exp (Complex.I * Real.pi * s)) /
          ((1 + t : ℂ) ^ ((lam : ℂ)⁻¹)))

end Audit.A3331s28
