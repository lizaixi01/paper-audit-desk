import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1855

def mediated (values : List Nat) : Bool :=
  (values.filter (fun q => q != 0 && q != 11)).all fun q =>
    values.any fun a => values.any fun b => a != b && a+b == 2*q

def sequenceWithEndpoints (mask : Nat) : List Nat :=
  0 :: (((List.range 10).filter mask.testBit).map (·+1) ++ [11])

def listed (values : List Nat) : Bool :=
  ([2,4,5,8] : List Nat).any values.contains

def claim_1 : Prop :=
  mediated [0,2,4,5,8,11] = true ∧
  (List.range 1024).all (fun mask =>
    let values := sequenceWithEndpoints mask
    if values.length < 6 && listed values then !mediated values else true) = true

def motzkin (x y : ℝ) : ℝ :=
  x^4*y^2 + x^2*y^4 + 1 - 3*x^2*y^2

noncomputable def threeSquares (x y : ℝ) : ℝ :=
  (1-x*y^2)^2 + 2*(Real.sqrt x * y - x*Real.sqrt x*y)^2 + (x*y-x^2*y)^2

def claim_2 : Prop :=
  (∀ x y : ℝ, 0 ≤ x → motzkin x y = threeSquares x y) ∧
  (∀ x y : ℝ, 0 ≤ motzkin x y)

def firstCircuit (x y : ℝ) : ℝ :=
  20*x^4*y^4 + x^4 + 400 - 100*x^2*y

def secondCircuit (x y : ℝ) : ℝ :=
  30*x^4*y^4 + 3*y^4 + 400 - 100*x*y^2

def examplePolynomial (x y : ℝ) : ℝ :=
  50*x^4*y^4 + x^4 + 3*y^4 + 800 - 100*x*y^2 - 100*x^2*y

def claim_3 : Prop :=
  ∀ x y : ℝ, examplePolynomial x y = firstCircuit x y + secondCircuit x y ∧
    0 ≤ firstCircuit x y ∧ 0 ≤ secondCircuit x y

end Audit.A1855
