import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s10

open Classical

noncomputable def fedObjective {N d : ℕ}
    (p : Fin N → ℝ) (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin N, p k * F k w

noncomputable def meanLocalGradientNormSq {N d : ℕ}
    (p : Fin N → ℝ) (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin N, p k * ‖gradient (F k) w‖ ^ 2

noncomputable def localDissimilarity {N d : ℕ}
    (p : Fin N → ℝ) (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let m := meanLocalGradientNormSq p F w
  let g := ‖gradient (fedObjective p F) w‖ ^ 2
  if m = g then 1 else if g = 0 then 0 else Real.sqrt (m / g)

def claim_1 : Prop :=
  ∀ (N d : ℕ) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ k : Fin N, 0 ≤ p k) →
    (∑ k : Fin N, p k = 1) →
    (∃ F0 : EuclideanSpace ℝ (Fin d) → ℝ, ∀ k : Fin N, F k = F0) →
    ∀ w : EuclideanSpace ℝ (Fin d), localDissimilarity p F w = 1

end Audit.A3728s10
