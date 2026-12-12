import Mathlib

set_option autoImplicit false

namespace Audit.A2535s16

inductive Lit (Var : Type) where
| pos (v : Var) : Lit Var
| neg (v : Var) : Lit Var
deriving DecidableEq

def coherentAssign {Var : Type} (assign : Lit Var -> Option Bool) : Prop :=
  ∀ v : Var, assign (Lit.neg v) = (assign (Lit.pos v)).map fun b => !b

def satisfiesClause {Var : Type} (assign : Lit Var -> Option Bool) (clause : Finset (Lit Var)) : Prop :=
  ∃ lit ∈ clause, assign lit = some true

def satisfiesFormula {Var : Type} (assign : Lit Var -> Option Bool) (formula : Finset (Finset (Lit Var))) : Prop :=
  ∀ clause ∈ formula, satisfiesClause assign clause

def logicallyImpliesClause {Var : Type} (formula : Finset (Finset (Lit Var))) (clause : Finset (Lit Var)) : Prop :=
  ∀ assign : Lit Var -> Option Bool, coherentAssign assign -> satisfiesFormula assign formula -> satisfiesClause assign clause

def claim_1 : Prop :=
  ∀ (Var : Type) [DecidableEq Var] (n m : Nat) (x : Var) (a : Fin n -> Lit Var) (b : Fin m -> Lit Var) (formula : Finset (Finset (Lit Var))),
    insert (Lit.pos x) (Finset.image a Finset.univ) ∈ formula ->
    insert (Lit.neg x) (Finset.image b Finset.univ) ∈ formula ->
    logicallyImpliesClause formula (Finset.image a Finset.univ ∪ Finset.image b Finset.univ)

end Audit.A2535s16
