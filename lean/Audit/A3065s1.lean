import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s1

def NCPoly : Type := List (Fin 9) → ℂ

def polyAdd (p q : NCPoly) : NCPoly :=
  fun x => p x + q x

def polySub (p q : NCPoly) : NCPoly :=
  fun x => p x - q x

def zeroPoly : NCPoly :=
  fun _ => 0

def oneWord (a : Fin 9) : NCPoly :=
  fun x => if x = [a] then 1 else 0

def twoWords (a b : Fin 9) : NCPoly :=
  fun x => if x = [a, b] then 1 else 0

def threeWords (a b c : Fin 9) : NCPoly :=
  fun x => if x = [a, b, c] then 1 else 0

def b1 : Fin 9 := ⟨0, by decide⟩
def b2 : Fin 9 := ⟨1, by decide⟩
def b3 : Fin 9 := ⟨2, by decide⟩
def i12 : Fin 9 := ⟨3, by decide⟩
def j12 : Fin 9 := ⟨4, by decide⟩
def i13 : Fin 9 := ⟨5, by decide⟩
def j13 : Fin 9 := ⟨6, by decide⟩
def i23 : Fin 9 := ⟨7, by decide⟩
def j23 : Fin 9 := ⟨8, by decide⟩

def mu12 : NCPoly :=
  polyAdd
    (polySub (threeWords b3 b1 b2) (threeWords b3 b2 b1))
    (threeWords b3 i12 j12)

def mu13 : NCPoly :=
  polyAdd
    (polySub (threeWords b2 b1 b3) (threeWords b2 b3 b1))
    (threeWords b2 i13 j13)

def mu23 : NCPoly :=
  polyAdd
    (polySub (threeWords b1 b2 b3) (threeWords b1 b3 b2))
    (threeWords b1 i23 j23)

def muOfPair (p q : Fin 3) : NCPoly :=
  if p = 0 then
    if q = 1 then mu12 else mu13
  else if p = 1 then
    if q = 0 then mu12 else mu23
  else
    if q = 0 then mu13 else mu23

def framingPotential : NCPoly :=
  polyAdd
    (polyAdd
      (polySub (threeWords b3 b1 b2) (threeWords b3 b2 b1))
      (threeWords b3 i12 j12))
    (polyAdd
      (polyAdd
        (polySub (threeWords b2 b1 b3) (threeWords b2 b3 b1))
        (threeWords b2 i13 j13))
      (polyAdd
        (polySub (threeWords b1 b2 b3) (threeWords b1 b3 b2))
        (threeWords b1 i23 j23)))

def framingDerivative (x : Fin 9) : NCPoly :=
  if x = b1 then mu23
  else if x = b2 then mu13
  else if x = b3 then mu12
  else if x = i12 then twoWords j12 b3
  else if x = i13 then twoWords j13 b2
  else if x = i23 then twoWords j23 b1
  else if x = j12 then twoWords b3 i12
  else if x = j13 then twoWords b2 i13
  else if x = j23 then twoWords b1 i23
  else zeroPoly

def bSymbol (a : Fin 3) : Fin 9 :=
  if a = 0 then b1 else if a = 1 then b2 else b3

def iSymbol (a b : Fin 3) : Fin 9 :=
  if a = 0 then
    if b = 1 then i12 else i13
  else if a = 1 then
    if b = 0 then i12 else i23
  else
    if b = 0 then i13 else i23

def jSymbol (a b : Fin 3) : Fin 9 :=
  if a = 0 then
    if b = 1 then j12 else j13
  else if a = 1 then
    if b = 0 then j12 else j23
  else
    if b = 0 then j13 else j23

def claim_1 : Prop :=
  ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    framingDerivative (bSymbol a) = muOfPair b c ∧
    framingDerivative (iSymbol a b) = twoWords (jSymbol a b) (bSymbol c) ∧
    framingDerivative (jSymbol a b) = twoWords (bSymbol c) (iSymbol a b)

end Audit.A3065s1
