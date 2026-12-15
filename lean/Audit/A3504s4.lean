import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s4

structure BernoulliDistribution where
  probability : ℝ
  probability_nonnegative : 0 ≤ probability
  probability_at_most_one : probability ≤ 1

structure JointSource (X A : Type*) [Fintype X] [Fintype A] where
  mass : Bool → X → A → ℝ
  mass_nonnegative : ∀ y x a, 0 ≤ mass y x a
  mass_sum :
    (Finset.univ.sum (fun y =>
      (Finset.univ.sum (fun x =>
        (Finset.univ.sum (fun a => mass y x a)))))) = 1

structure Predictor (X A : Type*) where
  decision : X → A → BernoulliDistribution

def ExpectedLoss {X A : Type*} [Fintype X] [Fintype A]
    (source : JointSource X A)
    (ell : Bool → Bool → ℝ)
    (predictor : Predictor X A) : ℝ :=
  (Finset.univ.sum (fun y =>
    (Finset.univ.sum (fun x =>
      (Finset.univ.sum (fun a =>
        source.mass y x a *
          (predictor.decision x a).probability * ell true y +
        source.mass y x a *
          (1 - (predictor.decision x a).probability) * ell false y))))))

def ExpectedSquaredLoss {X A : Type*} [Fintype X] [Fintype A]
    (source : JointSource X A)
    (regressor : X → A → ℝ) : ℝ :=
  (Finset.univ.sum (fun y =>
    (Finset.univ.sum (fun x =>
      (Finset.univ.sum (fun a =>
        source.mass y x a * (regressor x a - if y then 1 else 0) ^ 2))))))

structure BayesRegressor {X A : Type*} [Fintype X] [Fintype A]
    (source : JointSource X A) where
  regressor : X → A → ℝ
  optimal :
    ∀ r : X → A → ℝ,
      ExpectedSquaredLoss source regressor ≤ ExpectedSquaredLoss source r

def JointMassOfPredictor {X A : Type*} [Fintype X] [Fintype A]
    (source : JointSource X A)
    (predictor : Predictor X A) : Bool → A → Bool → ℝ :=
  fun b a y =>
    (Finset.univ.sum (fun x =>
      source.mass y x a *
        if b then (predictor.decision x a).probability
        else 1 - (predictor.decision x a).probability))

structure ObliviousProperty (A : Type*) where
  law_property : (Bool → A → Bool → ℝ) → Prop

def SatisfiesObliviousProperty {X A : Type*} [Fintype X] [Fintype A]
    (property : ObliviousProperty A)
    (source : JointSource X A)
    (predictor : Predictor X A) : Prop :=
  property.law_property (JointMassOfPredictor source predictor)

def DerivedFrom {X A : Type*} [Fintype X] [Fintype A]
    (predictor : Predictor X A)
    (regressor : X → A → ℝ) : Prop :=
  ∃ g : ℝ → A → BernoulliDistribution,
    ∀ x a, predictor.decision x a = g (regressor x a) a

def claim_1 : Prop :=
  ∀ (X A : Type*) [Fintype X] [Fintype A]
    (source : JointSource X A)
    (bayesRegressor : BayesRegressor source)
    (ell : Bool → Bool → ℝ)
    (property : ObliviousProperty A),
    ∃ (optimalPredictor : Predictor X A),
      (SatisfiesObliviousProperty property source optimalPredictor ∧
        ∀ (predictor : Predictor X A),
          SatisfiesObliviousProperty property source predictor →
            ExpectedLoss source ell optimalPredictor ≤
              ExpectedLoss source ell predictor) ∧
      DerivedFrom optimalPredictor bayesRegressor.regressor

end Audit.A3504s4
