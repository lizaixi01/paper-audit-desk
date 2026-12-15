import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s28

open Complex

/-- The integrand z^(s-1)/(1-z)^(1/λ) from the paper. -/
noncomputable def integrandF (lam : ℝ) (s : ℂ) (z : ℂ) : ℂ :=
  z ^ (s - 1) / (1 - z) ^ ((1 / lam : ℝ) : ℂ)

/-- Parametrisation of the circle of radius δ, counter-clockwise from -δ. -/
noncomputable def circ (δ t : ℝ) : ℂ :=
  δ * cexp (Complex.I * (Real.pi + 2 * Real.pi * t))

/-- The contour integral along C, parametrised:
from -R to -δ along the negative real axis, then counter-clockwise around the
circle of radius δ, then back from -δ to -R. -/
noncomputable def Cint (lam : ℝ) (s : ℂ) (R δ : ℝ) : ℂ :=
  (∫ t in (0:ℝ)..1,
      integrandF lam s (-R + (R - δ) * t) * ((R - δ : ℝ) : ℂ))
  + (∫ t in (0:ℝ)..1,
      integrandF lam s (circ δ t) *
        (δ * (2 * Real.pi) * Complex.I * cexp (Complex.I * (Real.pi + 2 * Real.pi * t))))
  + (∫ t in (0:ℝ)..1,
      integrandF lam s (-δ - (R - δ) * t) * (-(R - δ : ℝ) : ℂ))

def claim_1 : Prop :=
  ∀ lam R δ : ℝ, ∀ s : ℂ,
    0 < lam → lam < 1 → 0 < δ → δ < 1 → δ < R →
    0 < s.re → s.re < 1 / lam →
    Cint lam s R δ =
      (∫ t in R..δ,
          (t : ℂ) ^ (s - 1) * cexp (-(Complex.I * Real.pi * s)) /
            (1 + (t : ℂ)) ^ ((1 / lam : ℝ) : ℂ))
      + (∫ θ in (-Real.pi)..Real.pi,
          Complex.I * (R : ℂ) ^ s * cexp (Complex.I * s * θ) /
            (1 - (R : ℂ) * cexp (Complex.I * θ)) ^ ((1 / lam : ℝ) : ℂ))
      + (∫ t in δ..R,
          (t : ℂ) ^ (s - 1) * cexp (Complex.I * Real.pi * s) /
            (1 + (t : ℂ)) ^ ((1 / lam : ℝ) : ℂ))

end Audit.A3331s28
