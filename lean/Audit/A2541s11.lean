import Mathlib

set_option autoImplicit false

namespace Audit.A2541s11

inductive Lit (V : Type) where
  | pos : V -> Lit V
  | neg : V -> Lit V
def litHolds {V : Type} (a : V -> Bool) : Lit V -> Prop
  | Lit.pos v => a v = true
  | Lit.neg v => a v = false
def cubeHolds {V : Type} (a : V -> Bool) (C : Finset (Lit V)) : Prop :=
  ∀ l ∈ C, litHolds a l
def disjunctionOfCubesHolds {V ι : Type} (a : V -> Bool)
    (cubes : ι -> Finset (Lit V)) : Prop :=
  ∃ i, cubeHolds a (cubes i)
def isTautology {V ι : Type} (cubes : ι -> Finset (Lit V)) : Prop :=
  ∀ a, disjunctionOfCubesHolds a cubes
def coversCompleteSearchSpace {V ι : Type} (cubes : ι -> Finset (Lit V)) : Prop :=
  ∀ a, ∃ i, cubeHolds a (cubes i)
def validCubePartitioning {V ι : Type} (cubes : ι -> Finset (Lit V)) : Prop :=
  coversCompleteSearchSpace cubes
def negationOfDisjunctionOfCubes {V ι : Type} (cubes : ι -> Finset (Lit V)) :
    (V -> Bool) -> Prop :=
  fun a => ¬ disjunctionOfCubesHolds a cubes
def claim_1 : Prop :=
  ∀ (V ι : Type) (cubes : ι -> Finset (Lit V))
    (cdclSolverCanRefute : ((V -> Bool) -> Prop) -> Prop)
    (duringValidationPhase supportsProofLogging : Prop),
    (∀ φ : (V -> Bool) -> Prop, cdclSolverCanRefute φ -> ¬ ∃ a, φ a) ->
    duringValidationPhase ->
    supportsProofLogging ->
    (validCubePartitioning cubes ↔ isTautology cubes) ∧
    (cdclSolverCanRefute (negationOfDisjunctionOfCubes cubes) ->
      isTautology cubes)

end Audit.A2541s11
