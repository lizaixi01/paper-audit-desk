import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s1

open MeasureTheory

noncomputable def condprob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E F : Set Ω) : ℝ :=
  ((μ (E ∩ F)).toReal) / ((μ F).toReal)

noncomputable def gamma {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y ŷ : Ω → Bool) (a : Bool) : ℝ × ℝ :=
  (condprob μ {ω | ŷ ω = true} {ω | A ω = a ∧ Y ω = false},
   condprob μ {ω | ŷ ω = true} {ω | A ω = a ∧ Y ω = true})

def equalOdds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A Y ŷ : Ω → Bool) : Prop :=
  ∀ y : Bool,
    condprob μ {ω | ŷ ω = true} {ω | A ω = false ∧ Y ω = y} =
      condprob μ {ω | ŷ ω = true} {ω | A ω = true ∧ Y ω = y}

def equalOpportunity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A Y ŷ : Ω → Bool) : Prop :=
  condprob μ {ω | ŷ ω = true} {ω | A ω = false ∧ Y ω = true} =
    condprob μ {ω | ŷ ω = true} {ω | A ω = true ∧ Y ω = true}

def claim_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Y ŷ : Ω → Bool),
    (equalOdds μ A Y ŷ ↔ gamma μ A Y ŷ false = gamma μ A Y ŷ true) ∧
    (equalOpportunity μ A Y ŷ ↔ (gamma μ A Y ŷ false).2 = (gamma μ A Y ŷ true).2)

end Audit.A3504s1
