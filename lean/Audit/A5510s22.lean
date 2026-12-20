import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5510s22

-- Example 4.9. Retain the printed weak inequality, including equality.
noncomputable def profile (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-(n : ℝ)) 0 then Real.exp x else 0

def claim_1 : Prop :=
  ∀ m n : ℕ, 0 < n → n ≤ m →
    (⨆ x : ℝ, |profile m x - profile n x|) = Real.exp (-(n : ℝ))

end Audit.A5510s22
