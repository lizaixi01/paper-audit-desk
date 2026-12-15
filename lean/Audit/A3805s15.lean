import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s15

noncomputable def powerFactor (lambda degree : ℝ) : ℝ :=
  Real.rpow (degree * lambda + 1) (1 / degree)

noncomputable def powerFactorPlus (lambda degree : ℝ) : ℝ :=
  Real.rpow ((degree + 1) * lambda + 1) (1 / (degree + 1))

def claim_1 : Prop :=
  ∀ (d f : ℕ → ℕ) (V1 V2 : Finset ℕ) (lambda : ℝ) (delta : ℕ),
    0 < lambda →
    1 ≤ delta →
    (∀ v ∈ V1, 1 ≤ d v) →
    (∀ v ∈ V2, 1 ≤ d v) →
    (∀ v ∈ V1, d v ≤ delta) →
    (∀ v ∈ V2, f v ≤ d v) →
    V1.card = delta →
    (∏ v ∈ V1, powerFactor lambda (d v : ℝ)) +
        lambda * (∏ v ∈ V2,
          powerFactorPlus lambda (f v : ℝ) /
            powerFactorPlus lambda (d v : ℝ)) ≥
      powerFactorPlus lambda (delta : ℝ) *
        (∏ v ∈ V1, powerFactor lambda (d v : ℝ))

end Audit.A3805s15
