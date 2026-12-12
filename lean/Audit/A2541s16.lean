import Mathlib

set_option autoImplicit false

namespace Audit.A2541s16

inductive CLit (V : Type*) where
  | pos : V → CLit V
  | neg : V → CLit V
deriving DecidableEq

def negLit {V : Type*} : CLit V → CLit V
  | CLit.pos v => CLit.neg v
  | CLit.neg v => CLit.pos v

def evalLit {V : Type*} (assign : V → Option Bool) : CLit V → Option Bool
  | CLit.pos v => assign v
  | CLit.neg v => (assign v).map (fun b => Bool.not b)

def satisfiesClause {V : Type*} (assign : V → Option Bool) (C : Finset (CLit V)) : Prop :=
  ∃ l ∈ C, evalLit assign l = some true

def satisfiesFormula {V : Type*} (assign : V → Option Bool) (F : List (Finset (CLit V))) : Prop :=
  ∀ C ∈ F, satisfiesClause assign C

def logicallyImplies {V : Type*} (F F' : List (Finset (CLit V))) : Prop :=
  ∀ assign : V → Option Bool, satisfiesFormula assign F → satisfiesFormula assign F'

def claim_1 : Prop :=
  ∀ (V : Type*) [DecidableEq V] (x : V) (n m : ℕ) (a : Fin n → CLit V) (b : Fin m → CLit V)
    (F : List (Finset (CLit V))),
    insert (CLit.pos x) (Finset.univ.image a) ∈ F →
    insert (CLit.neg x) (Finset.univ.image b) ∈ F →
    logicallyImplies F [(Finset.univ.image a) ∪ (Finset.univ.image b)]

end Audit.A2541s16
