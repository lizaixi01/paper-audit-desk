import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s5

def EqualizedOdds {Ω A : Type}
    (conditionalPositiveRate : (Ω → Bool) → A → Bool → ℝ)
    (protectedAttribute : Ω → A)
    (predictor : Ω → Bool) : Prop :=
  ∀ a₁ a₂ y,
    conditionalPositiveRate predictor (protectedAttribute a₁) y =
      conditionalPositiveRate predictor (protectedAttribute a₂) y

def EqualOpportunity {Ω A : Type}
    (conditionalPositiveRate : (Ω → Bool) → A → Bool → ℝ)
    (protectedAttribute : Ω → A)
    (predictor : Ω → Bool) : Prop :=
  ∀ a₁ a₂,
    conditionalPositiveRate predictor (protectedAttribute a₁) true =
      conditionalPositiveRate predictor (protectedAttribute a₂) true

def OptimalUnder {Ω : Type}
    (expectedLoss : (Ω → Bool) → ℝ)
    (property : (Ω → Bool) → Prop)
    (predictor : Ω → Bool) : Prop :=
  ∀ other, property other → expectedLoss predictor ≤ expectedLoss other

def claim_1 : Prop :=
  ∀ (Ω X A Y : Type)
    (sourceDistribution : (Y → X → A → Prop) → Prop)
    (loss : Bool → Bool → ℝ)
    (expectedLoss : (Ω → Bool) → ℝ)
    (conditionalPositiveRate : (Ω → Bool) → A → Bool → ℝ)
    (protectedAttribute : Ω → A)
    (bayesOptimalRegressor : (Ω → ℝ) → Prop)
    (derivedFrom : (Ω → ℝ) → (Ω → A) → (Ω → Bool) → Prop)
    (regressor : Ω → ℝ),
    sourceDistribution (fun _ _ _ => True) →
    bayesOptimalRegressor regressor →
    (∃ predictor,
      EqualizedOdds conditionalPositiveRate protectedAttribute predictor ∧
      OptimalUnder expectedLoss
        (EqualizedOdds conditionalPositiveRate protectedAttribute) predictor ∧
      derivedFrom regressor protectedAttribute predictor) ∧
    (∃ predictor,
      EqualOpportunity conditionalPositiveRate protectedAttribute predictor ∧
      OptimalUnder expectedLoss
        (EqualOpportunity conditionalPositiveRate protectedAttribute) predictor ∧
      derivedFrom regressor protectedAttribute predictor)

end Audit.A3504s5
