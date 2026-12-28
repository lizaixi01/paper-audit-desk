import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s33

open scoped BigOperators

noncomputable def gradNorm {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖fderiv ℝ F w‖

noncomputable def globF {d N : ℕ} (p : Fin N → ℝ) (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin N, p k * F k w

noncomputable def localH {d : ℕ} (Fk : EuclideanSpace ℝ (Fin d) → ℝ) (mu : ℝ)
    (wt w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Fk w + (mu / 2) * ‖w - wt‖ ^ 2

noncomputable def wBar {d N : ℕ} (p : Fin N → ℝ) (wk : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin N, p k • wk k

noncomputable def barMu (mu Lm : ℝ) : ℝ := mu - Lm

noncomputable def IsLSmooth {d : ℕ} (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d),
    ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖

noncomputable def HessianLowerBound {d : ℕ} (Lm : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ
    (fun w : EuclideanSpace ℝ (Fin d) => F w + (Lm / 2) * ‖w‖ ^ 2)

noncomputable def BLocalDissimilar {d N : ℕ} (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (B : ℝ) : Prop :=
  (∑ k : Fin N, p k * (gradNorm (F k) w) ^ 2)
    ≤ B ^ 2 * (gradNorm (globF p F) w) ^ 2

noncomputable def GammaInexactAt {d : ℕ} (mu gamma : ℝ)
    (Fk : EuclideanSpace ℝ (Fin d) → ℝ)
    (wt wk : EuclideanSpace ℝ (Fin d)) : Prop :=
  gradNorm (localH Fk mu wt) wk ≤ gamma * gradNorm (localH Fk mu wt) wt

def claim_1 : Prop :=
  ∀ (d N : ℕ) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (mu gamma L Lm B : ℝ)
    (wt : EuclideanSpace ℝ (Fin d))
    (wk : Fin N → EuclideanSpace ℝ (Fin d)),
    0 < N →
    0 ≤ gamma →
    gamma ≤ 1 →
    0 < L →
    0 < Lm →
    0 < barMu mu Lm →
    0 ≤ B →
    (∀ k : Fin N, 0 ≤ p k) →
    (∑ k : Fin N, p k = 1) →
    (∀ k : Fin N, Differentiable ℝ (F k)) →
    (∀ k : Fin N, IsLSmooth L (F k)) →
    (∀ k : Fin N, HessianLowerBound Lm (F k)) →
    BLocalDissimilar p F wt B →
    fderiv ℝ (globF p F) wt ≠ 0 →
    (∀ k : Fin N, GammaInexactAt mu gamma (F k) wt (wk k)) →
    ‖wBar p wk - wt‖ ≤ (B * (1 + gamma) / barMu mu Lm) * gradNorm (globF p F) wt

end Audit.A3728s33
