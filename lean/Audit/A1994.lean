import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1994

def slope (x y : ℚ) := 3*x^2/(2*y)
def tangentX (x y : ℚ) := slope x y^2-2*x
def tangentY (x y : ℚ) := -(slope x y*tangentX x y + (y-slope x y*x))
def printedX (x y c : ℚ) := (x^4-8*c*x)/(4*y^2)
def printedY (x y c : ℚ) := (-x^6-20*c*x^3+8*c^2)/(8*y^3)

def claim_1 : Prop := ∀ (c : ℤ) (x y : ℚ), y ≠ 0 → y^2-x^3=c →
  (printedX x y c,printedY x y c)=(tangentX x y,tangentY x y)

def claim_2 : Prop := (printedX 2 3 1,printedY 2 3 1) = (0,-1) ∧
  (tangentX 2 3,tangentY 2 3) = (0,1) ∧
  printedY 2 3 1 ^ 2 - printedX 2 3 1 ^ 3 = 1

end Audit.A1994
