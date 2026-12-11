import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A1998

def hamming (u v : List Nat) := (u.zip v).countP (fun (x,y) => x != y)

def penultimateE : List Nat := [0,1,0,1,0]
def lastPrintedE : List Nat := [1,1,0,0,0]
def lastFigureE : List Nat := [1,1,0,1,0]

def eShift (positions : Nat) (multiplier : Nat) (w : List Nat) :=
  (w.zipIdx.map fun (d,i) => (d + if i=positions then multiplier else 0)%3)

def zeroWord : List Nat := [0,0]
def firstUnit : List Nat := [1,0]
def twiceFirst : List Nat := [2,0]

def claim_1 : Prop := hamming penultimateE lastPrintedE = 1
def claim_2 : Prop := hamming penultimateE lastFigureE = 1
def claim_3 : Prop := eShift 1 2 zeroWord = twiceFirst ∧ eShift 1 2 firstUnit = zeroWord
def claim_4 : Prop := eShift 0 2 zeroWord = twiceFirst ∧ eShift 0 2 firstUnit = zeroWord

end Audit.A1998
