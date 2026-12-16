import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s28

noncomputable def gradVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

noncomputable def gradNormSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) : ℝ :=
  ‖gradVec f x‖ ^ 2

noncomputable def globalObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (f_i : Fin N → E → ℝ) (x : E) : ℝ :=
  (1 / (N : ℝ)) * ∑ i, f_i i x

noncomputable def claim_1 : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (N K R S : ℕ) (β μ σ δ : ℝ),
    0 < N → 0 < K → 1 ≤ R → S = N → 0 < β → 0 ≤ σ → 0 ≤ δ →
    ∀ (f : E → ℝ) (f_i : Fin N → E → ℝ) (x0 x_star : E)
      (Ω : Type*) [MeasurableSpace Ω] (prob : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure prob] (g_i : Fin N → E → Ω → E),
      (∀ x, f x = globalObj N f_i x) →
      (∀ x, f x_star ≤ f x) →
      (∃ (A : Fin N → E →L[ℝ] E) (xs : Fin N → E),
        ∀ i x, f_i i x - f_i i (xs i) =
          (1 / 2) * @inner ℝ E _ (x - xs i) (A i (x - xs i))) →
      (∀ i x, (∫ ω, g_i i x ω ∂prob) = gradVec (f_i i) x) →
      (∀ i x, (∫ ω, ‖g_i i x ω - gradVec (f_i i) x‖ ^ 2 ∂prob) ≤ σ ^ 2) →
      (∀ i x y, ‖fderiv ℝ (f_i i) x - fderiv ℝ (f_i i) y‖ ≤ β * ‖x - y‖) →
      (∀ i x, ‖fderiv ℝ (fun z => fderiv ℝ (f_i i) z) x -
        fderiv ℝ (fun z => fderiv ℝ f z) x‖ ≤ δ) →
      (∀ i x v, -δ * ‖v‖ ^ 2 ≤
        (fderiv ℝ (fun z => fderiv ℝ (f_i i) z) x v) v) →
      let D : ℝ := ‖x0 - x_star‖
      let Fstar : ℝ := f x_star
      let F : ℝ := f x0 - Fstar
      (μ > 0 →
        (∀ i x y, (fderiv ℝ (f_i i) x) (y - x) ≤
          -(f_i i x - f_i i y + (μ / 2) * ‖x - y‖ ^ 2)) →
        max (20 * β / μ)
          (max ((44 * δ * (K : ℝ) + 20 * μ * (K : ℝ)) / μ)
            (20 * (K : ℝ))) ≤ (R : ℝ) →
        ∃ (p : Fin R → Fin K → ℝ) (eta_l : ℝ) (out : Ω → E) (C : ℝ),
          (∀ r k, 0 ≤ p r k) ∧
          (∑ r, ∑ k, p r k) = 1 ∧
          eta_l ≤ min (min (1 / (10 * β)) (1 / (22 * δ * (K : ℝ))))
            (1 / (10 * μ * (K : ℝ))) ∧
          0 < C ∧
          (∫ ω, gradNormSq f (out ω) ∂prob) ≤
            C * (β * σ ^ 2 / (μ * (R : ℝ) * (K : ℝ) * (N : ℝ)) +
              μ * D ^ 2 * Real.exp
                (-(μ / (20 * β + 44 * δ * (K : ℝ) + 20 * μ * (K : ℝ))) *
                  (R : ℝ) * (K : ℝ)))) ∧
      ((∀ x v, -δ * ‖v‖ ^ 2 ≤
          (fderiv ℝ (fun z => fderiv ℝ f z) x v) v) →
        ∃ (p : Fin R → Fin K → ℝ) (eta_l : ℝ) (out : Ω → E) (C : ℝ),
          (∀ r k, 0 ≤ p r k) ∧
          (∑ r, ∑ k, p r k) = 1 ∧
          eta_l ≤ min (1 / (10 * β)) (1 / (22 * δ * (K : ℝ))) ∧
          0 < C ∧
          (∫ ω, gradNormSq f (out ω) ∂prob) ≤
            C * (σ * Real.sqrt (β * F) /
                Real.sqrt ((R : ℝ) * (K : ℝ) * (N : ℝ)) +
              (β + δ * (K : ℝ)) * F / ((R : ℝ) * (K : ℝ))))

end Audit.A3673s28
