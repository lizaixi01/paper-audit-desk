import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s1

noncomputable def cCoef (d : ℕ) (α : ℝ) : ℝ :=
  (2 * Real.rpow Real.pi ((d : ℝ) / 2) * Real.Gamma (1 - α / 2)) /
    (α * Real.rpow 2 α * Real.Gamma (((d : ℝ) + α) / 2))

noncomputable def principalIntegral (d : ℕ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  ∫ t in {t : EuclideanSpace ℝ (Fin d) | ε ≤ ‖t‖ ∧ ‖t‖ ≤ ε⁻¹},
    (1 - Real.cos (inner ℝ t x)) / Real.rpow ‖t‖ ((d : ℝ) + α)

def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (α : ℝ), 0 < α → α < 2 →
    ∀ x : EuclideanSpace ℝ (Fin d),
      Filter.Tendsto (fun ε : ℝ => principalIntegral d α x ε)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (cCoef d α * Real.rpow ‖x‖ α))

end Audit.A10234s1
