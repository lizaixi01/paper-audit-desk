import Mathlib

set_option autoImplicit false

namespace Audit.A2535s11

inductive Lit (Var : Type) where
| pos (v : Var) : Lit Var
| neg (v : Var) : Lit Var
def litTrue {Var : Type} (a : Var → Bool) (l : Lit Var) : Prop :=
match l with
| Lit.pos v => a v = true
| Lit.neg v => a v = false
def cubeHolds {Var : Type} (a : Var → Bool) (c : Finset (Lit Var)) : Prop :=
∀ l ∈ c, litTrue a l
def disjHolds {Var : Type} (a : Var → Bool) (cubes : Finset (Finset (Lit Var))) : Prop :=
∃ c ∈ cubes, cubeHolds a c
def isTautology {Var : Type} (cubes : Finset (Finset (Lit Var))) : Prop :=
∀ a : Var → Bool, disjHolds a cubes
def coversCompleteSearchSpace {Var : Type} (cubes : Finset (Finset (Lit Var))) : Prop :=
∀ a : Var → Bool, disjHolds a cubes
def validCubeSplitting {Var : Type} (cubes : Finset (Finset (Lit Var))) : Prop :=
coversCompleteSearchSpace cubes
def validatePhaseChecksTautology {Var : Type} (cubes : Finset (Finset (Lit Var))) : Prop :=
(¬ ∃ a : Var → Bool, ¬ disjHolds a cubes) → isTautology cubes
structure ProofLoggingCDCLSolver (Var : Type) where
supportsProofLogging : Prop
canRefuteNegatedDisj : Finset (Finset (Lit Var)) → Prop
sound : ∀ cubes : Finset (Finset (Lit Var)), canRefuteNegatedDisj cubes → ¬ ∃ a : Var → Bool, ¬ disjHolds a cubes
def claim_1 : Prop :=
∀ (Var : Type) (cubes : Finset (Finset (Lit Var))) (solver : ProofLoggingCDCLSolver Var),
solver.supportsProofLogging →
(validCubeSplitting cubes ↔ isTautology cubes) ∧
validatePhaseChecksTautology cubes ∧
(solver.canRefuteNegatedDisj cubes → isTautology cubes)

end Audit.A2535s11
