import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s51

inductive TaskKind where
  | circle
  | gather

inductive AgentKind where
  | pointMass
  | ant
  | humanoid

structure StateActionTyping (n m : ℕ) where
  S : Set (Fin n → ℝ)
  A : Set (Fin m → ℝ)

def stateDim : AgentKind → ℕ
  | AgentKind.pointMass => 9
  | AgentKind.ant => 32
  | AgentKind.humanoid => 102

def actionDim : AgentKind → ℕ
  | AgentKind.pointMass => 2
  | AgentKind.ant => 8
  | AgentKind.humanoid => 10

def constraintCount : TaskKind → ℕ
  | TaskKind.circle => 1
  | TaskKind.gather => 1

def experimentalCombination : AgentKind → TaskKind → Prop
  | AgentKind.pointMass, TaskKind.circle => True
  | AgentKind.pointMass, TaskKind.gather => True
  | AgentKind.ant, TaskKind.circle => True
  | AgentKind.ant, TaskKind.gather => True
  | AgentKind.humanoid, TaskKind.circle => True
  | AgentKind.humanoid, TaskKind.gather => False

def distinctAgents : Prop :=
  AgentKind.pointMass ≠ AgentKind.ant ∧
  AgentKind.pointMass ≠ AgentKind.humanoid ∧
  AgentKind.ant ≠ AgentKind.humanoid

def printedDimensions : Prop :=
  stateDim AgentKind.pointMass = 9 ∧
  actionDim AgentKind.pointMass = 2 ∧
  stateDim AgentKind.ant = 32 ∧
  actionDim AgentKind.ant = 8 ∧
  stateDim AgentKind.humanoid = 102 ∧
  actionDim AgentKind.humanoid = 10

def printedStateActionTyping : Prop :=
  Nonempty (StateActionTyping 9 2) ∧
  Nonempty (StateActionTyping 32 8) ∧
  Nonempty (StateActionTyping 102 10)

def allCombinationsExceptHumanoidGather : Prop :=
  ∀ (a : AgentKind) (t : TaskKind),
    experimentalCombination a t ↔ ¬ (a = AgentKind.humanoid ∧ t = TaskKind.gather)

def claim_1 : Prop :=
  distinctAgents ∧
  printedDimensions ∧
  printedStateActionTyping ∧
  constraintCount TaskKind.circle = 1 ∧
  constraintCount TaskKind.gather = 1 ∧
  allCombinationsExceptHumanoidGather

end Audit.A10246s51
