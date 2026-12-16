import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2389s2

def claim_1 : Prop := ∀ t θ : ℝ, |t| ≤ 0.1 → 0 < θ → θ < 1 → deriv (fun s => -(t ^ 2 * (1 - s)) / (8 * (1 + s * t) ^ ((3 : ℝ) / 2))) θ = ((3 - θ) * t + 2) * t ^ 2 / (16 * (1 + θ * t) ^ ((5 : ℝ) / 2)) ∧ 0 < deriv (fun s => -(t ^ 2 * (1 - s)) / (8 * (1 + s * t) ^ ((3 : ℝ) / 2))) θ

end Audit.A2389s2
