import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2739s2

noncomputable def claim_1 : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) (a A : 𝕜),
    let c : 𝕜 := inner 𝕜 x y
    let I₁ : ℝ :=
      RCLike.re ((A * ‖y‖ ^ 2 - (‖c‖ : 𝕜)) *
        (star c - star a * ‖y‖ ^ 2))
    let I₂ : ℝ := ‖y‖ ^ 2 * RCLike.re (inner 𝕜 (A • y - x) (x - a • y))
    I₁ - I₂ = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖c‖ ^ 2

end Audit.A2739s2
