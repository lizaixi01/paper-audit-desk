import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Audit.A1735

def singleMergeCount (before after : Nat) : Prop :=
  2 ≤ before ∧ after = before - 1

def firstPhaseCanExit (terminals : Nat) (rho : ℝ) : Prop :=
  ∃ count : Nat, Relation.ReflTransGen singleMergeCount terminals count ∧ (count : ℝ) ≤ rho

def claim_1 : Prop :=
  ∀ (terminals : Nat) (rho : ℝ), 0 < terminals → 0 ≤ rho → rho ≤ (terminals : ℝ) →
    firstPhaseCanExit terminals rho

end Audit.A1735
