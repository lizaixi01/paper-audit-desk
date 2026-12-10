import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace Audit.A1761

open scoped BigOperators

abbrev GridStep := Int × Int

def confinedWalk (steps : Finset GridStep) : Nat → Int → Int → Int
  | 0, u, v => if u=0 ∧ v=0 then 1 else 0
  | n+1, u, v =>
    if u<0 ∨ v<0 then 0
    else ∑ d ∈ steps, confinedWalk steps n (u-d.1) (v-d.2)

def stepValid (steps : Finset GridStep) : Prop :=
  ∀ d ∈ steps, -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧ d ≠ (0,0)

def kernelCoeff (steps : Finset GridStep) (u v : Int) : Nat → Int
  | 0 => -confinedWalk steps 0 u v
  | n+1 =>
    (∑ d ∈ steps, confinedWalk steps n (u-d.1) (v-d.2)) - confinedWalk steps (n+1) u v

def boundaryCoeff (steps : Finset GridStep) (u v : Int) : Nat → Int
  | 0 => if u=0 ∧ v=0 then -1 else 0
  | n+1 =>
    (∑ d ∈ steps, if u = -1 ∧ d.1 = -1 then confinedWalk steps n (u-d.1) (v-d.2) else 0) +
    (∑ d ∈ steps, if v = -1 ∧ d.2 = -1 then confinedWalk steps n (u-d.1) (v-d.2) else 0) -
    (∑ d ∈ steps, if (u = -1 ∧ d.1 = -1) ∧ (v = -1 ∧ d.2 = -1)
      then confinedWalk steps n (u-d.1) (v-d.2) else 0)

def claim_1 : Prop := ∀ steps : Finset GridStep, stepValid steps →
  ∀ (u v : Int) (degree : Nat), kernelCoeff steps u v degree = boundaryCoeff steps u v degree

end Audit.A1761
