import Mathlib
import Audit.A3825
import Audit.A3825s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3825s23

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3825.claim_23 ↔ Audit.A3825s23.claim_1 := by
  have hlog : ∀ x : ℝ, Audit.A3825.bsLogTwo x = Real.logb 2 x := by
    intro x
    rfl
  have htherm : ∀ x : ℝ, Audit.A3825.bsThermalEntropyFormula x = Audit.A3825s23.gEntropy x := by
    intro x
    rfl
  have henergy : ∀ k N S : ℝ, Audit.A3825.bsGaussianOutputEnergy k N S = Audit.A3825s23.gaussianOutputEnergy S N k := by
    intro k N S
    rfl
  have hdisc : ∀ k N S : ℝ, Audit.A3825.bsGaussianEntropyDiscriminant k N S = Audit.A3825s23.gaussianD S N k := by
    intro k N S
    rfl
  have hCE : ∀ k N S : ℝ, Audit.A3825.bsPrintedGaussianCE k N S = Audit.A3825s23.gaussianCE S N k := by
    intro k N S
    rfl
  constructor
  · intro h S N k hS hN hk hk1
    obtain ⟨hh1, hh2⟩ := h k N S hk hk1 hN hS
    constructor
    · rw [← hlog, ← hCE]
      exact hh1
    · rw [← hlog, ← hCE]
      exact hh2
  · intro h k N S hk hk1 hN hS
    obtain ⟨hh1, hh2⟩ := h S N k hS hN hk hk1
    constructor
    · rw [hlog, hCE]
      exact hh1
    · rw [hlog, hCE]
      exact hh2

end Sub.S3825s23
