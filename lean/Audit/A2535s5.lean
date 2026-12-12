import Mathlib

set_option autoImplicit false

namespace Audit.A2535s5

def varA : Int := 1
def varB : Int := 2
def varC : Int := 3
def varD : Int := 4

def textualClauses : List (Finset Int) :=
  [ {varA, varB, -varC},
    {-varA, -varB, varC},
    {varB, varC, -varD},
    {-varB, -varC, varD},
    {varA, varC, varD},
    {-varA, -varC, -varD},
    {-varA, varB, varD},
    {varA, -varB, -varD} ]

def dimacsClauses : List (Finset Int) :=
  [ {1, 2, -3},
    {-1, -2, 3},
    {2, 3, -4},
    {-2, -3, 4},
    {-1, -3, -4},
    {1, 3, 4},
    {-1, 2, 4},
    {1, -2, -4} ]

def formulaF : Finset (Finset Int) :=
  textualClauses.toFinset

def upSimplify (F : Finset (Finset Int)) (l : Int) : Finset (Finset Int) :=
  (F.filter (fun C => ¬ (l ∈ C))).image (fun C => C.erase (-l))

inductive UpDerivesEmpty : Finset (Finset Int) → Prop where
  | emptyClause {F : Finset (Finset Int)} : ∅ ∈ F → UpDerivesEmpty F
  | conflictingUnits {F : Finset (Finset Int)} {l : Int} :
      ({l} : Finset Int) ∈ F → ({-l} : Finset Int) ∈ F → UpDerivesEmpty F
  | propagate {F : Finset (Finset Int)} {l : Int} :
      ({l} : Finset Int) ∈ F → UpDerivesEmpty (upSimplify F l) → UpDerivesEmpty F

def negUnits (C : Finset Int) : Finset (Finset Int) :=
  C.image (fun l => {-l})

def asymTaut (F : Finset (Finset Int)) (C : Finset Int) : Prop :=
  UpDerivesEmpty (F ∪ negUnits C)

def hasRAT (F : Finset (Finset Int)) (C : Finset Int) (x : Int) : Prop :=
  x ∈ C ∧ ∀ D ∈ F, (-x) ∈ D → asymTaut F (C ∪ D.erase (-x))

def afterFirstAddition : Finset (Finset Int) :=
  insert {-varA} formulaF

def afterDeletion : Finset (Finset Int) :=
  afterFirstAddition.erase {-varA, varB, varD}

def afterSecondAddition : Finset (Finset Int) :=
  insert {varB} afterDeletion

def afterEmptyAddition : Finset (Finset Int) :=
  insert ∅ afterSecondAddition

def claim_1 : Prop :=
  varA = 1 ∧ varB = 2 ∧ varC = 3 ∧ varD = 4 ∧
  textualClauses.length = 8 ∧
  dimacsClauses.length = 8 ∧
  textualClauses.toFinset = formulaF ∧
  dimacsClauses.toFinset = formulaF ∧
  formulaF.card = 8 ∧
  hasRAT formulaF {-varA} (-varA) ∧
  (({varA, varB, -varC} ∈ formulaF) ∧
    UpDerivesEmpty (formulaF ∪ {{varA}, {-varB}, {varC}})) ∧
  (({varA, varC, varD} ∈ formulaF) ∧
    UpDerivesEmpty (formulaF ∪ {{varA}, {-varC}, {-varD}})) ∧
  (({varA, -varB, -varD} ∈ formulaF) ∧
    UpDerivesEmpty (formulaF ∪ {{varA}, {varB}, {varD}})) ∧
  asymTaut formulaF ({-varA} ∪ (({varA, varB, -varC} : Finset Int).erase varA)) ∧
  asymTaut formulaF ({-varA} ∪ (({varA, varC, varD} : Finset Int).erase varA)) ∧
  asymTaut formulaF ({-varA} ∪ (({varA, -varB, -varD} : Finset Int).erase varA)) ∧
  ({-varA, varB, varD} ∈ afterFirstAddition) ∧
  afterDeletion = afterFirstAddition.erase {-varA, varB, varD} ∧
  hasRAT afterDeletion {varB} varB ∧
  UpDerivesEmpty afterSecondAddition ∧
  (∅ ∈ afterEmptyAddition)

end Audit.A2535s5
