import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s27

noncomputable def proxObj (d : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (mu : ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => F w + (mu / 2) * ‖w - w0‖ ^ 2

noncomputable def gammaInexact (d : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (mu gamma : ℝ)
    (w0 wk : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ gamma ∧ gamma ≤ 1 ∧
    ‖gradient (proxObj d F mu w0) wk‖ ≤
      gamma * ‖gradient (proxObj d F mu w0) w0‖

noncomputable def LipschitzSmooth (d : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d),
    ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖

noncomputable def HessianLowerBound (d : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (Lminus : ℝ) : Prop :=
  ∀ (x v : EuclideanSpace ℝ (Fin d)),
    -Lminus * ‖v‖ ^ 2 ≤ ((fderiv ℝ (fderiv ℝ F) x) v) v

def barMu (mu Lminus : ℝ) : ℝ := mu - Lminus

noncomputable def claim_1 : Prop :=
  ∀ (d N : ℕ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L Lminus mu gamma : ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)),
    0 < Lminus →
    0 < barMu mu Lminus →
    (∀ k : Fin N, ContDiff ℝ 2 (F k)) →
    (∀ k : Fin N, LipschitzSmooth d (F k) L) →
    (∀ k : Fin N, HessianLowerBound d (F k) Lminus) →
    ∀ (t : ℕ) (k : Fin N) (wk : EuclideanSpace ℝ (Fin d)),
      gammaInexact d (F k) mu gamma (w t) wk →
      ‖wk - w t‖ ≤
        ((1 + gamma) / barMu mu Lminus) * ‖gradient (F k) (w t)‖

end Audit.A3728s27
