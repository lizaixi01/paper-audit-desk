import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s53

inductive ExpEnv
  | pointCircle
  | antCircle
  | humanoidCircle
  | pointGather
  | antGather

inductive ExpAlgorithm
  | cpo
  | pdo
  | trpo
  | fixedPenalty

inductive RolloutSpec
  | between (lo hi : Nat)
  | exactValue (n : Nat)

structure ParamValues where
  batch : Nat
  rollout : RolloutSpec
  maxConstraint : Rat
  failureHorizon : Option Nat
  predictorSteps : Option Nat
  predictorCoeff : Option Rat
  lambdaCGAE : Rat

def expectedParams (e : ExpEnv) : ParamValues :=
  match e with
  | ExpEnv.pointCircle =>
      { batch := 50000
        rollout := RolloutSpec.between 50 65
        maxConstraint := 5
        failureHorizon := some 5
        predictorSteps := some 25
        predictorCoeff := some 1
        lambdaCGAE := 1 }
  | ExpEnv.antCircle =>
      { batch := 100000
        rollout := RolloutSpec.exactValue 500
        maxConstraint := 10
        failureHorizon := some 20
        predictorSteps := some 25
        predictorCoeff := some 1
        lambdaCGAE := (1 : Rat) / 2 }
  | ExpEnv.humanoidCircle =>
      { batch := 50000
        rollout := RolloutSpec.exactValue 1000
        maxConstraint := 10
        failureHorizon := some 20
        predictorSteps := some 25
        predictorCoeff := some 1
        lambdaCGAE := (1 : Rat) / 2 }
  | ExpEnv.pointGather =>
      { batch := 50000
        rollout := RolloutSpec.exactValue 15
        maxConstraint := (1 : Rat) / 10
        failureHorizon := none
        predictorSteps := none
        predictorCoeff := none
        lambdaCGAE := 1 }
  | ExpEnv.antGather =>
      { batch := 100000
        rollout := RolloutSpec.exactValue 500
        maxConstraint := (1 : Rat) / 5
        failureHorizon := some 20
        predictorSteps := some 10
        predictorCoeff := some ((1 : Rat) / 100)
        lambdaCGAE := (1 : Rat) / 2 }

def claim_1 : Prop :=
  ∃ p : ExpAlgorithm → ExpEnv → ParamValues,
    ∀ (a : ExpAlgorithm) (e : ExpEnv), p a e = expectedParams e

end Audit.A10246s53
