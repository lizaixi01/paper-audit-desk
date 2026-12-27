import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2739s1

def claim_1 : Prop :=
  (∀ (𝕜 : Type) [RCLike 𝕜] (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      (A a : 𝕜) (x y : H),
    (RCLike.re (inner 𝕜 (A • y - x) (x - a • y)) ≥ 0 ↔
      ‖x - ((a + A) / 2) • y‖ ≤ (1 / 2 : ℝ) * ‖A - a‖ * ‖y‖) ∧
    ((RCLike.re (inner 𝕜 (A • y - x) (x - a • y)) ≥ 0 ∨
        ‖x - ((a + A) / 2) • y‖ ≤ (1 / 2 : ℝ) * ‖A - a‖ * ‖y‖) →
      (0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖(inner 𝕜 x y)‖ ^ 2 ∧
        ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖(inner 𝕜 x y)‖ ^ 2 ≤
          (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * ‖y‖ ^ 4))) ∧
  (∀ (C : ℝ), 0 < C →
    (∀ (𝕜 : Type) [RCLike 𝕜] (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (A a : 𝕜) (x y : H),
      RCLike.re (inner 𝕜 (A • y - x) (x - a • y)) ≥ 0 →
        ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖(inner 𝕜 x y)‖ ^ 2 ≤
          C * ‖A - a‖ ^ 2 * ‖y‖ ^ 4) →
    (1 / 4 : ℝ) ≤ C)

end Audit.A2739s1
