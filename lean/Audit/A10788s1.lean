import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10788s1

-- The numerator uses the continuous argument along C.  The denominator
-- uses the principal power since Re (1 - z) > 0 on all three pieces.
noncomputable def kimHankelPiece (lam : ℝ) (s : ℂ)
    (z : ℝ → ℂ) (argLift : ℝ → ℝ) (a b : ℝ) : ℂ :=
  ∫ u in a..b,
    Complex.exp ((s - 1) * ((Real.log ‖z u‖ : ℂ) + Complex.I * (argLift u : ℂ))) /
      (1 - z u) ^ ((1 : ℂ) / (lam : ℂ)) * deriv z u

-- Equation (3.2), with the rays parameterized by distance to the origin.
noncomputable def kimHankelContour (lam : ℝ) (s : ℂ) (R δ : ℝ) : ℂ :=
  kimHankelPiece lam s (fun t => -(t : ℂ)) (fun _ => -Real.pi) R δ +
  kimHankelPiece lam s (fun θ => (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    (fun θ => θ) (-Real.pi) Real.pi +
  kimHankelPiece lam s (fun t => -(t : ℂ)) (fun _ => Real.pi) δ R

def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ) (R δ : ℝ),
    0 < lam → lam < 1 → 0 < s.re → s.re < 1 / lam →
    -- [REPAIR] Make the implicit positive inner radius and outer cutoff explicit.
    0 < δ → δ < 1 → δ < R →
    kimHankelContour lam s R δ =
      (∫ t in R..δ,
        (t : ℂ) ^ (s - 1) * Complex.exp (-Complex.I * (Real.pi : ℂ) * s) /
          (1 + (t : ℂ)) ^ ((1 : ℂ) / (lam : ℂ))) +
      -- [REPAIR] Both printed R's in the middle integral of (3.3) denote
      -- the radius δ of the circle specified immediately after (3.2).
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.I * (δ : ℂ) ^ s * Complex.exp (Complex.I * s * (θ : ℂ)) /
          (1 - (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^
            ((1 : ℂ) / (lam : ℂ))) +
      (∫ t in δ..R,
        (t : ℂ) ^ (s - 1) * Complex.exp (Complex.I * (Real.pi : ℂ) * s) /
          (1 + (t : ℂ)) ^ ((1 : ℂ) / (lam : ℂ)))

end Audit.A10788s1
