import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s22

open Filter

noncomputable def c0 (δ θ : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (1 + (1 - δ ^ 2) / (1 - δ - θ)) +
    (1 + 1 / Real.sqrt 2) * ((1 + δ) ^ 2 / (1 - δ - θ))

noncomputable def c2 (δ θ : ℝ) : ℝ :=
  2 * c0 δ θ / (1 - δ - θ) +
    2 * θ * (1 + δ) / (1 - δ - θ) ^ 2 +
    (1 + δ) / (1 - δ - θ)

noncomputable def smallValue : ℝ :=
  2 * (4 * Real.sqrt 2 + 1 + 1 / Real.sqrt 2) + 1

def claim_1 : Prop :=
  Tendsto (fun q : ℝ × ℝ => c2 q.1 q.2) (nhds (0, 0)) (nhds smallValue) ∧
    smallValue ≤ 16

end Audit.A10232s22
