import Mathlib

set_option autoImplicit false

namespace Audit.A2535s15

inductive Lit where
  | pos : ℕ -> Lit
  | neg : ℕ -> Lit
deriving DecidableEq

abbrev Clause := Finset Lit

abbrev Formula := List Clause

def evalLit (a : ℕ -> Bool) : Lit -> Bool
  | Lit.pos v => a v
  | Lit.neg v => !(a v)

def SatisfiesClause (a : ℕ -> Bool) (C : Clause) : Prop :=
  ∃ l ∈ C, evalLit a l = true

def SatisfiesFormula (a : ℕ -> Bool) (F : Formula) : Prop :=
  ∀ C ∈ F, SatisfiesClause a C

def Satisfiable (F : Formula) : Prop :=
  ∃ a, SatisfiesFormula a F

def Unsatisfiable (F : Formula) : Prop :=
  ¬ Satisfiable F

def LogicallyImplies (F F' : Formula) : Prop :=
  ∀ a, SatisfiesFormula a F -> SatisfiesFormula a F'

def SatPreserving (F F' : Formula) : Prop :=
  Unsatisfiable F ∨ (Satisfiable F ∧ Satisfiable F')

def UnsatPreserving (F F' : Formula) : Prop :=
  Satisfiable F ∨ (Unsatisfiable F ∧ Unsatisfiable F')

def SatEquiv (F F' : Formula) : Prop :=
  (Satisfiable F ∧ Satisfiable F') ∨ (Unsatisfiable F ∧ Unsatisfiable F')

def ClauseAddition (F F' : Formula) : Prop :=
  ∃ G H C, F = G ++ H ∧ F' = G ++ C :: H

def ClauseElimination (F F' : Formula) : Prop :=
  ∃ G H C, F = G ++ C :: H ∧ F' = G ++ H

def claim_1 : Prop :=
  (∀ a v, evalLit a (Lit.neg v) = !(evalLit a (Lit.pos v))) ∧
  (∀ a C, SatisfiesClause a C ↔ ∃ l ∈ C, evalLit a l = true) ∧
  (∀ a F, SatisfiesFormula a F ↔ ∀ C ∈ F, SatisfiesClause a C) ∧
  (∀ F, (∅ : Clause) ∈ F -> Unsatisfiable F) ∧
  (∀ F F', LogicallyImplies F F' ↔ ∀ a, SatisfiesFormula a F -> SatisfiesFormula a F') ∧
  (∀ F F', SatPreserving F F' ↔ (Unsatisfiable F ∨ (Satisfiable F ∧ Satisfiable F'))) ∧
  (∀ F F', UnsatPreserving F F' ↔ (Satisfiable F ∨ (Unsatisfiable F ∧ Unsatisfiable F'))) ∧
  (∀ F F', SatEquiv F F' ↔ ((Satisfiable F ∧ Satisfiable F') ∨ (Unsatisfiable F ∧ Unsatisfiable F'))) ∧
  (∀ F F', SatEquiv F F' ↔ (SatPreserving F F' ∧ UnsatPreserving F F')) ∧
  (∀ F F', LogicallyImplies F F' -> SatPreserving F F') ∧
  (∀ F F', SatPreserving F F' ↔ UnsatPreserving F' F) ∧
  (∀ F F', ClauseAddition F F' -> UnsatPreserving F F') ∧
  (∀ F F', ClauseElimination F F' -> SatPreserving F F')

end Audit.A2535s15
