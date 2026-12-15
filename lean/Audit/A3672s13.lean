import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s13

def claim_1 : Prop :=
  ∀ (m n : ℕ) (α : ℝ), 0 < m → m ≤ n → 0 ≤ α →
    ∀ x : ℝ, 0 ≤ x → x ≤ α * (m : ℝ) * (n : ℝ) →
      x / Real.sqrt ((m : ℝ) * (n : ℝ))
          + Real.sqrt (((m : ℝ) - 1) * (α * x - x ^ 2 / ((m : ℝ) * (n : ℝ))))
        ≤ ((m : ℝ) + Real.sqrt (m : ℝ)) * α * (n : ℝ) / 2
            / Real.sqrt ((m : ℝ) * (n : ℝ))
          + Real.sqrt (((m : ℝ) - 1)
            * (α * (((m : ℝ) + Real.sqrt (m : ℝ)) * α * (n : ℝ) / 2)
              - (((m : ℝ) + Real.sqrt (m : ℝ)) * α * (n : ℝ) / 2) ^ 2
                / ((m : ℝ) * (n : ℝ))))

end Audit.A3672s13
