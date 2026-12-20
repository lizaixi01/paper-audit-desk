import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s88

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (v ω l : ℕ) (approx : ℝ), 2 ≤ v → 1 ≤ l → l < ω → ω ≤ v →
    (Real.sqrt (1+1/((v:ℝ)*((v:ℝ)-1))))⁻¹ *
      Real.sqrt (1+((ω:ℝ)-(l:ℝ))/((l:ℝ)*(ω:ℝ))) < approx → 1 < approx

end Audit.A3816s88
