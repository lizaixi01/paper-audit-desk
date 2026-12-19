import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3250s7

open MeasureTheory

noncomputable def bccGreen (z : ℝ) : ℝ :=
  (1 / Real.pi ^ 3) *
    ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, ∫ k₃ in (0 : ℝ)..Real.pi,
      (1 - z * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ z : ℝ, |z| < 1 → bccGreen z = (₂F₁ (1 / 4 : ℝ) (-1 / 4 : ℝ) (1 : ℝ) (z ^ 2)) ^ 2

end Audit.A3250s7
