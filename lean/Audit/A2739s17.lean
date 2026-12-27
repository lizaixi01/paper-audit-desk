import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2739s17

def claim_1 : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (a A : 𝕜) (C : ℝ),
    0 < C →
    (∀ (x y : H) (a' A' : 𝕜),
      RCLike.re (inner 𝕜 (A' • y - x) (x - a' • y)) ≥ 0 →
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖inner 𝕜 x y‖ ^ 2 ≤
        C * ‖A' - a'‖ ^ 2 * ‖y‖ ^ 4) →
    ∀ (y m : H),
      ‖y‖ = 1 →
      a ≠ A →
      ‖m‖ = 1 →
      inner 𝕜 m y = 0 →
      ‖(((A + a) / 2) • y + ((A - a) / 2) • m)‖ ^ 2 -
          ‖inner 𝕜 (((A + a) / 2) • y + ((A - a) / 2) • m) y‖ ^ 2 ≤
        C * ‖A - a‖ ^ 2

end Audit.A2739s17
