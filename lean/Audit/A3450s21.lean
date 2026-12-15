import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s21

open MeasureTheory

def MultilinearForm {X : Type*} {m : ℕ}
    (κ : (Fin m → X → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin m) (f g : Fin m → X → ℝ) (a b : ℝ),
    κ (Function.update f i (fun x => a * f i x + b * g i x)) =
      a * κ f + b * κ g

def claim_1 : Prop :=
  ∀ (X Ω : Type*) [Fintype X] [Fintype Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (κ : (Fin m → X → ℝ) → ℝ),
    MultilinearForm κ →
    ∀ (f : Fin m → X → ℝ) (g : Fin m → Ω → X → ℝ),
      (∀ i x, ∫ ω, g i ω x ∂μ = f i x) →
      (∫ ω, κ (fun i x => g i ω x) ∂μ) = κ f

end Audit.A3450s21
