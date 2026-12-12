import Mathlib

set_option autoImplicit false

namespace Audit.A2541s5

abbrev Lit := Fin 4 × Bool
abbrev Clause := Finset Lit
abbrev Formula := List Clause
def negLit (l : Lit) : Lit := (l.1, !l.2)
def aPos : Lit := (0, true)
def aNeg : Lit := (0, false)
def bPos : Lit := (1, true)
def bNeg : Lit := (1, false)
def cPos : Lit := (2, true)
def cNeg : Lit := (2, false)
def dPos : Lit := (3, true)
def dNeg : Lit := (3, false)
def paperF : Formula :=
  [ {aPos, bPos, cNeg},
    {aNeg, bNeg, cPos},
    {bPos, cPos, dNeg},
    {bNeg, cNeg, dPos},
    {aPos, cPos, dPos},
    {aNeg, cNeg, dNeg},
    {aNeg, bPos, dPos},
    {aPos, bNeg, dNeg} ]
def figureF : Formula :=
  [ {aPos, bPos, cNeg},
    {aNeg, bNeg, cPos},
    {bPos, cPos, dNeg},
    {bNeg, cNeg, dPos},
    {aNeg, cNeg, dNeg},
    {aPos, cPos, dPos},
    {aNeg, bPos, dPos},
    {aPos, bNeg, dNeg} ]
def UpStep (F G : Formula) : Prop :=
  ∃ l : Lit, ({l} : Clause) ∈ F ∧
    G = (F.filter (fun C => l ∉ C)).map (fun C => C.erase (negLit l))
inductive UpSteps : Formula → Formula → Prop where
  | refl (F : Formula) : UpSteps F F
  | step {F G H : Formula} : UpStep F G → UpSteps G H → UpSteps F H
def UpDerivesEmpty (F : Formula) : Prop :=
  ∃ G : Formula, UpSteps F G ∧
    ((∅ : Clause) ∈ G ∨
      ∃ l : Lit, ({l} : Clause) ∈ G ∧ ({negLit l} : Clause) ∈ G)
def AsymTaut (F : Formula) (C : Clause) : Prop :=
  ∃ L : List Lit, L.toFinset = C ∧
    UpDerivesEmpty (F ++ L.map (fun l => ({negLit l} : Clause)))
def RATOn (F : Formula) (C : Clause) (x : Lit) : Prop :=
  x ∈ C ∧ ∀ D ∈ F, negLit x ∈ D → AsymTaut F (C ∪ (D.erase (negLit x)))
inductive ProofStep where
  | add (C : Clause) : ProofStep
  | del (C : Clause) : ProofStep
def AddCondition (F : Formula) (C : Clause) : Prop :=
  (∃ x : Lit, RATOn F C x) ∨ (C = ∅ ∧ UpDerivesEmpty F)
inductive DratSeq : Formula → List ProofStep → Formula → Prop where
  | nil (F : Formula) : DratSeq F [] F
  | addStep {F : Formula} {C : Clause} {rest : List ProofStep} {G : Formula} :
      AddCondition F C → DratSeq (F ++ [C]) rest G →
      DratSeq F (ProofStep.add C :: rest) G
  | delStep {F : Formula} {C : Clause} {rest : List ProofStep} {G : Formula} :
      DratSeq (F.erase C) rest G →
      DratSeq F (ProofStep.del C :: rest) G
def DratRefutation (F : Formula) (steps : List ProofStep) : Prop :=
  ∃ G : Formula, DratSeq F steps G ∧ (∅ : Clause) ∈ G
def dratSteps : List ProofStep :=
  [ ProofStep.add {aNeg},
    ProofStep.del {aNeg, bPos, dPos},
    ProofStep.add {bPos},
    ProofStep.add (∅ : Clause) ]
def intToLit (n : Int) : Lit :=
  if n = 1 then aPos
  else if n = -1 then aNeg
  else if n = 2 then bPos
  else if n = -2 then bNeg
  else if n = 3 then cPos
  else if n = -3 then cNeg
  else if n = 4 then dPos
  else if n = -4 then dNeg
  else aPos
def lineToClause (line : List Int) : Clause :=
  Finset.image intToLit line.toFinset
def dimacsLines : List (List Int) :=
  [ [1, 2, -3, 0],
    [-1, -2, 3, 0],
    [2, 3, -4, 0],
    [-2, -3, 4, 0],
    [-1, -3, -4, 0],
    [1, 3, 4, 0],
    [-1, 2, 4, 0],
    [1, -2, -4, 0] ]
def claim_1 : Prop :=
  List.Perm paperF figureF ∧
  dimacsLines.map lineToClause = figureF ∧
  intToLit 1 = aPos ∧ intToLit (-1) = aNeg ∧
  intToLit 2 = bPos ∧ intToLit (-2) = bNeg ∧
  intToLit 3 = cPos ∧ intToLit (-3) = cNeg ∧
  intToLit 4 = dPos ∧ intToLit (-4) = dNeg ∧
  paperF.length = 8 ∧ figureF.length = 8 ∧ dimacsLines.length = 8 ∧
  RATOn paperF {aNeg} aNeg ∧
  {aPos, bPos, cNeg} ∈ paperF ∧
  {aPos, cPos, dPos} ∈ paperF ∧
  {aPos, bNeg, dNeg} ∈ paperF ∧
  (∀ D ∈ paperF, aPos ∈ D →
    D = {aPos, bPos, cNeg} ∨ D = {aPos, cPos, dPos} ∨ D = {aPos, bNeg, dNeg}) ∧
  UpDerivesEmpty (paperF ++ [{aPos}, {bNeg}, {cPos}]) ∧
  UpDerivesEmpty (paperF ++ [{aPos}, {cNeg}, {dNeg}]) ∧
  UpDerivesEmpty (paperF ++ [{aPos}, {bPos}, {dPos}]) ∧
  DratRefutation figureF dratSteps

end Audit.A2541s5
