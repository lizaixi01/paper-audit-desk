import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s38

noncomputable def gradSq {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖fderiv ℝ f w‖ ^ 2

def globalObjective {N d : ℕ} (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ∑ k : Fin N, p k * F k w

noncomputable def expectedObjective {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (m : MeasureTheory.Measure Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  MeasureTheory.integral m (fun ω => f (w t ω))

noncomputable def expectedGradSq {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (m : MeasureTheory.Measure Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  MeasureTheory.integral m (fun ω => gradSq f (w t ω))

noncomputable def hitIterations (g : ℕ → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | g t < ε}

def claim_1 : Prop :=
  ∀ (N d : ℕ) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 : EuclideanSpace ℝ (Fin d))
    (L B Δ fStar : ℝ) (K : ℕ)
    (Ω : Type) [MeasurableSpace Ω]
    (m : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure m]
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
    f = globalObjective p F →
    (∀ k : Fin N, 0 ≤ p k) →
    (∑ k : Fin N, p k = 1) →
    (∀ k : Fin N, ConvexOn ℝ Set.univ (F k)) →
    0 < L →
    (∀ k : Fin N, ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (F k) x) →
    (∀ k : Fin N, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (F k) x - fderiv ℝ (F k) y‖ ≤ L * ‖x - y‖) →
    0 < K →
    K ≤ N →
    1 < B →
    B ≤ (1 / 2 : ℝ) * Real.sqrt (K : ℝ) →
    (∀ t : ℕ, ∀ ω : Ω,
      gradSq f (w t ω) = 0 ∨
        (∑ k : Fin N, p k * gradSq (F k) (w t ω)) ≤
          gradSq f (w t ω) * B ^ 2) →
    (∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ f x) →
    (∀ y : ℝ,
      (∀ x : EuclideanSpace ℝ (Fin d), y ≤ f x) → y ≤ fStar) →
    Δ = f w0 - fStar →
    (∀ ω : Ω, w 0 ω = w0) →
    (∀ t : ℕ,
      MeasureTheory.Integrable (fun ω : Ω => f (w t ω)) m ∧
      MeasureTheory.Integrable (fun ω : Ω => gradSq f (w t ω)) m) →
    (∀ t : ℕ,
      expectedObjective m f w (t + 1) ≤
        expectedObjective m f w t -
          (1 / (24 * L * B ^ 2)) * expectedGradSq m f w t) →
    ((∀ ε : ℝ, 0 < ε →
      expectedGradSq m f w
        (hitIterations (fun t : ℕ => expectedGradSq m f w t) ε) < ε) ∧
    Asymptotics.IsBigO
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε : ℝ =>
        (hitIterations (fun t : ℕ => expectedGradSq m f w t) ε : ℝ))
      (fun ε : ℝ => L * B ^ 2 * Δ / ε))

end Audit.A3728s38
