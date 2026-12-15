import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s21

open MeasureTheory Filter Topology

def FürediKomlósModel (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ₁ σ₂ : ℕ → Ω → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      μ {ω | |σ₁ n ω / (n : ℝ) - (1 / 2 : ℝ)| < ε})
      atTop (nhds 1)) ∧
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      μ {ω | σ₂ n ω < (1 + ε) * Real.sqrt (n : ℝ)})
      atTop (nhds 1))

def claim_1 : Prop :=
  ∀ (Ω : Type*) (_ : MeasurableSpace Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ₁ σ₂ : ℕ → Ω → ℝ),
    FürediKomlósModel Ω μ σ₁ σ₂

end Audit.A3672s21
