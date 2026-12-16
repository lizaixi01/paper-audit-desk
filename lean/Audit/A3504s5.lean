import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s5

structure SourceDistribution (X A : Type) [DecidableEq X] [DecidableEq A] where
  xSupport : Finset X
  aSupport : Finset A
  mass : Bool → X → A → ℝ

noncomputable def sourceTotalMass {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A) : ℝ :=
  ∑ y : Bool, ∑ x ∈ s.xSupport, ∑ a ∈ s.aSupport, s.mass y x a

noncomputable def expectedLoss {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A)
    (loss : Bool → Bool → ℝ)
    (predictor : X → A → Bool) : ℝ :=
  ∑ y : Bool, ∑ x ∈ s.xSupport, ∑ a ∈ s.aSupport,
    s.mass y x a * loss (predictor x a) y

noncomputable def conditionalPositiveRate {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A)
    (predictor : X → A → Bool)
    (a : A)
    (y : Bool) : ℝ :=
  let numerator :=
    ∑ x ∈ s.xSupport, s.mass y x a * if predictor x a then 1 else 0
  let denominator :=
    ∑ x ∈ s.xSupport, s.mass y x a
  if denominator = 0 then 0 else numerator / denominator

noncomputable def bayesOptimalRegressor {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A) : X → A → ℝ :=
  fun x a =>
    let numerator :=
      ∑ y : Bool, (if y then 1 else 0) * s.mass y x a
    let denominator :=
      ∑ y : Bool, s.mass y x a
    if denominator = 0 then 0 else numerator / denominator

noncomputable def equalizedOdds {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A)
    (predictor : X → A → Bool) : Prop :=
  ∀ a a' : A, ∀ y : Bool,
    conditionalPositiveRate s predictor a y =
      conditionalPositiveRate s predictor a' y

noncomputable def equalOpportunity {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A)
    (predictor : X → A → Bool) : Prop :=
  ∀ a a' : A,
    conditionalPositiveRate s predictor a true =
      conditionalPositiveRate s predictor a' true

noncomputable def derivedFrom {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A)
    (regressor : X → A → ℝ)
    (predictor : X → A → Bool) : Prop :=
  ∃ f : ℝ → A → Bool, ∀ x : X, ∀ a : A,
    predictor x a = f (regressor x a) a

noncomputable def optimalEqualizedOdds {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A)
    (loss : Bool → Bool → ℝ)
    (predictor : X → A → Bool) : Prop :=
  ∀ other : X → A → Bool, equalizedOdds s other →
    expectedLoss s loss predictor ≤ expectedLoss s loss other

noncomputable def optimalEqualOpportunity {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A)
    (loss : Bool → Bool → ℝ)
    (predictor : X → A → Bool) : Prop :=
  ∀ other : X → A → Bool, equalOpportunity s other →
    expectedLoss s loss predictor ≤ expectedLoss s loss other

def claim_1 : Prop :=
  ∀ {X A : Type} [DecidableEq X] [DecidableEq A]
    (s : SourceDistribution X A)
    (loss : Bool → Bool → ℝ),
    (∀ y : Bool, ∀ x ∈ s.xSupport, ∀ a ∈ s.aSupport, 0 ≤ s.mass y x a) →
    sourceTotalMass s = 1 →
    ∃ equalizedOddsPredictor : X → A → Bool,
      derivedFrom s (bayesOptimalRegressor s) equalizedOddsPredictor ∧
      equalizedOdds s equalizedOddsPredictor ∧
      optimalEqualizedOdds s loss equalizedOddsPredictor ∧
      ∃ equalOpportunityPredictor : X → A → Bool,
        derivedFrom s (bayesOptimalRegressor s) equalOpportunityPredictor ∧
        equalOpportunity s equalOpportunityPredictor ∧
        optimalEqualOpportunity s loss equalOpportunityPredictor

end Audit.A3504s5
