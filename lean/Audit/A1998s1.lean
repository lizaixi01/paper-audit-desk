import Mathlib

set_option autoImplicit false

namespace Audit.A1998s1

def unitVec (k : ℤ) : ℤ → ZMod 2 := fun j => if j = k then 1 else 0

def firstPrintedRow (R n : ℤ) : ℤ → ZMod 2 :=
  unitVec (-1) + ∑ i ∈ Finset.Icc 1 (R + n), unitVec i

def lastPrintedRow (L n : ℤ) : ℤ → ZMod 2 :=
  (∑ i ∈ Finset.Icc 1 (L + n + 1), unitVec (-i)) + ∑ i ∈ Finset.Icc 1 n, unitVec i

def claim_1 : Prop :=
  ∃ δ : ℤ, -(1 + 0 + 1) ≤ δ ∧ δ ≤ 1 + 0 + 1 ∧
    (lastPrintedRow 1 0 - firstPrintedRow 1 0 = unitVec δ ∨
      lastPrintedRow 1 0 - firstPrintedRow 1 0 = -unitVec δ)

end Audit.A1998s1
