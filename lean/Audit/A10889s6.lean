import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10889s6

noncomputable def lambda_c (fc : ℕ) : ℝ :=
  1 / (fc : ℝ)

noncomputable def circleDist (t t' : ℝ) : ℝ :=
  min (|t - t'|) (1 - (|t - t'|))

noncomputable def IsSupportOfAtomicMeasure (T : Finset ℝ) : Prop :=
  (∀ t ∈ T, 0 ≤ t ∧ t < 1) ∧
  ∃ a : ℝ → ℂ,
    (∀ t ∈ T, a t ≠ 0) ∧
    (∀ t : ℝ, 0 ≤ t ∧ t < 1 → t ∉ T → a t = 0)

noncomputable def Separated (fc : ℕ) (T : Finset ℝ) : Prop :=
  ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
    circleDist t t' ≥ 2 * lambda_c fc

noncomputable def trigPoly (fc : ℕ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  Finset.sum (Finset.Icc (-(fc : ℤ)) (fc : ℤ))
    (fun k =>
      c k * Complex.exp
        (Complex.I * ((2 : ℂ) * (Real.pi : ℂ) * (k : ℂ) * (t : ℂ))))

noncomputable def claim_1 : Prop :=
  ∀ (fc : ℕ), 128 ≤ fc →
  ∀ (T : Finset ℝ) (v : ℝ → ℂ),
    IsSupportOfAtomicMeasure T →
    (∀ t ∈ T, ‖v t‖ = 1) →
    Separated fc T →
    ∃ c : ℤ → ℂ,
      (∀ t ∈ T, trigPoly fc c t = v t) ∧
      (∀ t : ℝ, 0 ≤ t ∧ t < 1 → t ∉ T → ‖trigPoly fc c t‖ < 1)

end Audit.A10889s6
