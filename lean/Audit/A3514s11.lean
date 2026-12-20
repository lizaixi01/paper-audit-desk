import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s11

open scoped BigOperators

def claim_1 : Prop :=
  ∀ ρ δ α x : ℝ, 0 < ρ → ρ ≤ 1 → 0 < δ → δ < 1 → 0 < x → ρ*x ≤ α*(1-δ)*ρ*x + (1-α)*x → α ≤ 1 - ρ*δ/(1-ρ+ρ*δ)

end Audit.A3514s11
