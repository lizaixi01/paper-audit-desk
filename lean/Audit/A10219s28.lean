import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s28

noncomputable def yStar {E Ω : Type} (n : ℕ)
    (F : Set (E → ℝ)) (Y : Fin n → Ω → E) (ω : Ω) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ F, r = ∑ i : Fin n, f (Y i ω)}

noncomputable def sigmaSq {E Ω : Type} [MeasurableSpace Ω] (n : ℕ)
    (F : Set (E → ℝ)) (Y : Fin n → Ω → E)
    (μ : MeasureTheory.Measure Ω) : ℝ :=
  sSup {s : ℝ | ∃ f ∈ F,
    s = ∑ i : Fin n, ∫ ω : Ω, (f (Y i ω)) ^ 2 ∂μ}

noncomputable def expectedYStar {E Ω : Type} [MeasurableSpace Ω] (n : ℕ)
    (F : Set (E → ℝ)) (Y : Fin n → Ω → E)
    (μ : MeasureTheory.Measure Ω) : ℝ :=
  ∫ ω : Ω, yStar n F Y ω ∂μ

def claim_1 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E],
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ],
      ∀ (n : ℕ) (B : ℝ) (F : Set (E → ℝ)) (Y : Fin n → Ω → E),
        ProbabilityTheory.iIndepFun Y μ →
        (∀ i : Fin n, Measurable (Y i)) →
        Set.Countable F →
        (∀ f ∈ F, (fun x : E => - f x) ∈ F) →
        (∀ f ∈ F, ∀ i : Fin n,
          Measurable (fun ω : Ω => f (Y i ω))) →
        (∀ f ∈ F, ∀ x : E, |f x| ≤ B) →
        (∀ f ∈ F, ∀ i : Fin n,
          ∫ ω : Ω, f (Y i ω) ∂μ = 0) →
        ∀ t : ℝ, 0 ≤ t →
          μ {ω : Ω |
              t < |yStar n F Y ω - expectedYStar n F Y μ|} ≤
            ENNReal.ofReal
              (3 * Real.exp
                (- ((t / (K * B)) *
                  Real.log
                    (1 + (B * t) /
                      (sigmaSq n F Y μ + B * expectedYStar n F Y μ)))))

end Audit.A10219s28
