import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2905s5

def claimStrip (a b : ℝ) : Set ℂ :=
  {s : ℂ | a ≤ s.re ∧ s.re ≤ b}

def claim_1 : Prop :=
  ∀ (a b Q k A B alpha1 alpha2 beta1 beta2 : ℝ) (f : ℂ → ℂ),
    1 < Q + a →
    (0 < k ∧ k < Real.pi / (b - a)) →
    DifferentiableOn ℂ f (claimStrip a b) →
    (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ∈ claimStrip a b →
      ‖f s‖ < C * Real.exp (Real.exp (k * |s.im|))) →
    (∀ s : ℂ, s.re = a →
      ‖f s‖ ≤ A * Real.rpow ‖(Q : ℂ) + s‖ alpha1 *
        Real.rpow (Real.log ‖(Q : ℂ) + s‖) alpha2) →
    (∀ s : ℂ, s.re = b →
      ‖f s‖ ≤ B * Real.rpow ‖(Q : ℂ) + s‖ beta1 *
        Real.rpow (Real.log ‖(Q : ℂ) + s‖) beta2) →
    alpha1 ≥ beta1 →
    0 ≤ alpha1 → 0 ≤ alpha2 → 0 ≤ beta1 → 0 ≤ beta2 →
    ∀ s : ℂ, s ∈ claimStrip a b →
      ‖f s‖ ≤
        Real.rpow
          (A * Real.rpow ‖(Q : ℂ) + s‖ alpha1 *
            Real.rpow ‖Complex.log ((Q : ℂ) + s)‖ alpha2)
          ((b - s.re) / (b - a)) *
        Real.rpow
          (B * Real.rpow ‖(Q : ℂ) + s‖ beta1 *
            Real.rpow ‖Complex.log ((Q : ℂ) + s)‖ beta2)
          ((s.re - a) / (b - a))

end Audit.A2905s5
