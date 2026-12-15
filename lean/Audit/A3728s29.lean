import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s29

noncomputable def fedProxGrad {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (fderiv ℝ F w).adjoint 1

noncomputable def fedProxHess {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (fun v => fedProxGrad F v) w

noncomputable def fedProxObj {d N : ℕ} (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ∑ k, p k * F k w

noncomputable def fedProxBw {d N : ℕ} (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖fedProxGrad (fedProxObj p F) w‖ = 0 then 1
  else Real.sqrt ((∑ k, p k * ‖fedProxGrad (F k) w‖ ^ 2) /
    ‖fedProxGrad (fedProxObj p F) w‖ ^ 2)

def fedProxBoundedDissimilarity {d N : ℕ} (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ ε > 0, ∃ Bε : ℝ, ∀ w : EuclideanSpace ℝ (Fin d),
    ε < ‖fedProxGrad (fedProxObj p F) w‖ ^ 2 → fedProxBw p F w ≤ Bε

noncomputable def fedProxLocal {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (w0 : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => F w + μ / 2 * ‖w - w0‖ ^ 2

noncomputable def fedProxM {d N : ℕ} (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d))
    (wk ek : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k, p k • (fedProxGrad (F k) (wk k) - fedProxGrad (F k) w - ek k)

def claim_1 : Prop :=
  ∀ (d N : ℕ) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L Lminus μ γ B : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin d))
    (wk : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (ek : ℕ → Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ k, 0 ≤ p k) →
    (∑ k, p k) = 1 →
    fedProxBoundedDissimilarity p F →
    (∀ k, Differentiable ℝ (F k)) →
    (∀ k, Differentiable ℝ (fun v => fedProxGrad (F k) v)) →
    (∀ k x y, ‖fedProxGrad (F k) x - fedProxGrad (F k) y‖ ≤ L * ‖x - y‖) →
    0 < Lminus →
    (∀ k x v, -Lminus * ‖v‖ ^ 2 ≤
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ ((fedProxHess (F k) x) v) v) →
    0 < μ - Lminus →
    0 ≤ γ → γ ≤ 1 →
    ‖fedProxGrad (fedProxObj p F) (w t)‖ ≠ 0 →
    fedProxBw p F (w t) ≤ B →
    (∀ k, ‖fedProxGrad (fedProxLocal (F k) μ (w t)) (wk (t + 1) k)‖ ≤
      γ * ‖fedProxGrad (fedProxLocal (F k) μ (w t)) (w t)‖) →
    (∀ k, ek (t + 1) k =
      fedProxGrad (F k) (wk (t + 1) k) + μ • (wk (t + 1) k - w t)) →
    ‖fedProxM p F (w t) (wk (t + 1)) (ek (t + 1))‖ ≤
      ∑ k, p k * (L * ‖wk (t + 1) k - wk t k‖ + ‖ek (t + 1) k‖) ∧
    (∑ k, p k * (L * ‖wk (t + 1) k - wk t k‖ + ‖ek (t + 1) k‖)) ≤
      (L * (1 + γ) / (μ - Lminus) + γ) *
        (∑ k, p k * ‖fedProxGrad (F k) (w t)‖) ∧
    (L * (1 + γ) / (μ - Lminus) + γ) *
        (∑ k, p k * ‖fedProxGrad (F k) (w t)‖) ≤
      (L * (1 + γ) / (μ - Lminus) + γ) * B *
        ‖fedProxGrad (fedProxObj p F) (w t)‖

end Audit.A3728s29
