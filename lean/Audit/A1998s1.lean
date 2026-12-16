import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1998s1

def unitVec (i : ℤ) : ℤ → ZMod 2 := Pi.single i 1

def constructionEAppendedRow (L R n j : ℕ) : ℤ → ZMod 2 :=
  (∑ i ∈ Finset.Icc 1 j, unitVec (-(i : ℤ))) +
    (∑ i ∈ Finset.Icc 1 (R + n), unitVec (i : ℤ))

def constructionEFirstAppendedRow (L R n : ℕ) : ℤ → ZMod 2 :=
  unitVec (-1) + (∑ i ∈ Finset.Icc 1 (R + n), unitVec (i : ℤ))

def constructionELastAppendedRowAsPrinted (L R n : ℕ) : ℤ → ZMod 2 :=
  (∑ i ∈ Finset.Icc 1 (L + n + 1), unitVec (-(i : ℤ))) +
    (∑ i ∈ Finset.Icc 1 n, unitVec (i : ℤ))

def claim_1 : Prop :=
  ∀ (L R n : ℕ), 1 ≤ L → 1 ≤ R →
    ∃ δ : ℤ,
      (constructionELastAppendedRowAsPrinted L R n -
          constructionEAppendedRow L R n (L + n) = unitVec δ) ∨
      (constructionELastAppendedRowAsPrinted L R n -
          constructionEAppendedRow L R n (L + n) = -unitVec δ)

end Audit.A1998s1
