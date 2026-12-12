import Mathlib

set_option autoImplicit false

namespace Audit.A2389s2

noncomputable def R1 (t θ : ℝ) : ℝ := -(t ^ 2 * (1 - θ)) / (8 * (1 + θ * t) ^ ((3 / 2 : ℝ)))
noncomputable def claim_1 : Prop := ∀ t θ : ℝ, |t| ≤ (0.1 : ℝ) → 0 < θ → θ < 1 → deriv (fun s : ℝ => R1 t s) θ = (((3 - θ) * t + 2) * t ^ 2) / (16 * (1 + θ * t) ^ ((5 / 2 : ℝ))) ∧ (((3 - θ) * t + 2) * t ^ 2) / (16 * (1 + θ * t) ^ ((5 / 2 : ℝ))) > 0

end Audit.A2389s2
