import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3034s34

open Filter MeasureTheory

noncomputable def gammaIntegral (lam s : ℂ) : ℂ :=
  (lam ^ (-s)) *
    (Complex.Gamma s * Complex.Gamma ((1 / lam) - s) / Complex.Gamma (1 / lam))

noncomputable def ordinaryIntegral (lam s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-(1 / lam))

noncomputable def hankelLine (lam s : ℂ) (δ R : ℝ) : ℂ :=
  ∫ t in δ..R,
    (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-(1 / lam))

noncomputable def hankelApprox (lam s : ℂ) (R δ : ℝ) : ℂ :=
  hankelLine lam s δ R * Complex.exp (-Complex.I * (Real.pi : ℂ) * s) +
    (∫ θ in (-Real.pi)..Real.pi,
      Complex.I * (R : ℂ) ^ s *
        Complex.exp (Complex.I * s * (θ : ℂ)) *
        (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (1 / lam) *
        Complex.exp (Complex.I * (θ : ℂ))) +
    hankelLine lam s δ R * Complex.exp (Complex.I * (Real.pi : ℂ) * s)

def claim_1 : Prop :=
  ∀ lam : ℝ, ∀ s : ℂ,
    lam ∈ Set.Ioo 0 1 →
    0 < s.re → s.re < 1 / lam →
    lam ^ s * gammaIntegral lam s = ordinaryIntegral lam s ∧
    Tendsto
      (fun q : ℝ × ℝ => hankelApprox lam s q.1 q.2)
      (atTop ×ˢ nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s) *
        ordinaryIntegral lam s))

end Audit.A3034s34
