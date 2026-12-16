import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3034s30

noncomputable def pathIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℂ → E) (g : ℝ → ℂ) (a b : ℝ) : E :=
  ∫ θ in a..b, deriv g θ • f (g θ)

noncomputable def firstSegment (R δ : ℝ) (θ : ℝ) : ℂ :=
  -(R + θ * (R - δ))

noncomputable def circularArc (R : ℝ) (θ : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

noncomputable def lastSegment (R δ : ℝ) (θ : ℝ) : ℂ :=
  -(δ + θ * (δ - R))

noncomputable def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ) (R δ : ℝ),
    0 < lam → lam < 1 → 0 < s.re → s.re < 1 / lam →
    0 < δ → δ < 1 → δ < R →
    pathIntegral (fun z : ℂ => z ^ (s - 1) * (1 - z) ^ (-(1 / lam : ℂ)))
        (firstSegment R δ) 0 1 +
      pathIntegral (fun z : ℂ => z ^ (s - 1) * (1 - z) ^ (-(1 / lam : ℂ)))
        (circularArc δ) (-Real.pi) Real.pi +
      pathIntegral (fun z : ℂ => z ^ (s - 1) * (1 - z) ^ (-(1 / lam : ℂ)))
        (lastSegment R δ) 0 1 =
    (∫ t in R..δ, (t : ℂ) ^ (s - 1) * Complex.exp (-Complex.I * Real.pi * s) /
        (1 + (t : ℂ)) ^ (1 / lam : ℂ)) +
      (∫ θ in -Real.pi..Real.pi,
        Complex.I * (R : ℂ) ^ s * Complex.exp (Complex.I * s * (θ : ℂ)) /
          (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (1 / lam : ℂ)) +
      (∫ t in δ..R, (t : ℂ) ^ (s - 1) * Complex.exp (Complex.I * Real.pi * s) /
        (1 + (t : ℂ)) ^ (1 / lam : ℂ))

end Audit.A3034s30
