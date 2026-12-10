import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Audit.A1943

abbrev EdgeLabels := ℚ × ℚ

def shortArm : List EdgeLabels := [(1/4,1)]
def mediumArm : List EdgeLabels := [(1/3,3/4),(1/4,1)]
def longArm : List EdgeLabels := [(3/8,2/3),(1/3,3/4),(1/4,1)]
def longestArm : List EdgeLabels := [(5/12,3/5),(2/5,5/8),(3/8,2/3),(1/3,3/4),(1/4,1)]

def eSix : List (List EdgeLabels) := [mediumArm,mediumArm,mediumArm]
def eSeven : List (List EdgeLabels) := [shortArm,longArm,longArm]
def eEight : List (List EdgeLabels) := [shortArm,mediumArm,longestArm]

def edgeNormal (pair : EdgeLabels) : Bool := pair.1*pair.2 == 1/4

def validArm (arm : List EdgeLabels) : Bool :=
  arm.all edgeNormal &&
  (arm.zip (arm.drop 1)).all (fun p => p.1.2+p.2.1 == 1) &&
  ((arm.getLast?).map Prod.snd == some 1)

def validTree (arms : List (List EdgeLabels)) : Bool :=
  arms.all validArm &&
    (((arms.map (fun arm => arm.head?.map Prod.fst)).map (fun a => a.getD 0)).sum == 1)

def claim_1 : Prop := validTree eSix = true ∧ validTree eSeven = true ∧ validTree eEight = true

end Audit.A1943
