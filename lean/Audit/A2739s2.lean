import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2739s2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ {𝕜 H : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (a A : 𝕜) (x y : H),
    let ip : H → H → 𝕜 := fun u v => @inner 𝕜 H _ v u
    let I₁ : ℝ :=
      RCLike.re
        ((A * algebraMap ℝ 𝕜 (‖y‖ ^ 2) - algebraMap ℝ 𝕜 ‖ip x y‖) *
          (starRingEnd 𝕜 (ip x y) - starRingEnd 𝕜 a * algebraMap ℝ 𝕜 (‖y‖ ^ 2)))
    let I₂ : ℝ := ‖y‖ ^ 2 * RCLike.re (ip (A • y - x) (x - a • y))
    I₁ - I₂ = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖ip x y‖ ^ 2

end Audit.A2739s2
