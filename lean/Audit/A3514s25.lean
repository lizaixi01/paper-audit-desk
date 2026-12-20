import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s25

open scoped BigOperators

def claim_1 : Prop :=
  ∀ δ ρ : ℝ, 0 < δ → δ < 1 → 0 ≤ ρ → ρ ≤ 1 → 0 < 1-ρ+ρ*δ

end Audit.A3514s25
