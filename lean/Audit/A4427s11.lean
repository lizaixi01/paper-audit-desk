import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s11

open Finset
open scoped Classical

def claim_1 : Prop :=
  ∀ (R r : ℕ), 0 < R → r ≤ R → ∀ (c : Fin R → ℝ) (hi lo : ℝ),
    IsGreatest (Set.range c) hi → IsLeast (Set.range c) lo →
  ∀ δ : ℝ, 0 < δ →
    let μ := (∑ j, c j) / R
    let V := (∑ j, (c j - μ)^2) / R
    let bad := univ.filter (fun u : Fin r ↪ Fin R => δ ≤ |(∑ i, c (u i)) - r * μ|)
    (bad.card : ℝ) / Fintype.card (Fin r ↪ Fin R) ≤
      2 * Real.exp (-(δ^2) / (2 * r * V + δ * (hi - lo)))

end Audit.A4427s11
