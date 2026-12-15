import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3268s28

/-- Piecewise parametrised contour: from -R to -δ along the negative real axis,
then counter-clockwise once around the circle of radius δ, then from -δ back
to -R along the negative real axis. -/
noncomputable def contourIntegral (R δ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ t in (0:ℝ)..1,
      f ((-R : ℂ) + ((R - δ) * t : ℝ)) * ((R - δ) : ℂ)) +
  (∫ t in (0:ℝ)..1,
      f (δ * Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * t))) *
        (δ * (2 * Real.pi) * Complex.I *
          Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * t)))) +
  (∫ t in (0:ℝ)..1,
      f ((-δ : ℂ) - ((R - δ) * t : ℝ)) * (-((R - δ) : ℂ)))

def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ) (R δ : ℝ),
    0 < lam ∧ lam < 1 →
    0 < Complex.re s ∧ Complex.re s < 1 / lam →
    0 < δ ∧ δ < 1 ∧ δ < R →
    contourIntegral R δ (fun z => z ^ (s - 1) / (1 - z) ^ ((1 : ℂ) / lam)) =
      -(∫ t in Set.Ioc δ R,
          (t : ℂ) ^ (s - 1) * Complex.exp (-(Complex.I * Real.pi * s)) /
            (1 + (t : ℂ)) ^ ((1 : ℂ) / lam)) +
      (∫ θ in -Real.pi..Real.pi,
          Complex.I * (R : ℂ) ^ s * Complex.exp (Complex.I * s * θ) /
            (1 - (R : ℂ) * Complex.exp (Complex.I * θ)) ^ ((1 : ℂ) / lam)) +
      ∫ t in Set.Ioc δ R,
        (t : ℂ) ^ (s - 1) * Complex.exp (Complex.I * Real.pi * s) /
          (1 + (t : ℂ)) ^ ((1 : ℂ) / lam)

end Audit.A3268s28
