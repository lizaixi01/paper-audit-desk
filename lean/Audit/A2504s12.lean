import Mathlib

set_option autoImplicit false

namespace Audit.A2504s12

open Polynomial
open scoped Classical

abbrev V66 : Type := (Fin 3 → ZMod 4) × (Fin 63 → ZMod 4)

noncomputable def lPoly : Polynomial (ZMod 4) := 1 + X + X ^ 2

noncomputable def fPoly : Polynomial (ZMod 4) :=
  X ^ 56 + 2 * X ^ 55 + 3 * X ^ 54 + 2 * X ^ 53 + 3 * X ^ 52 +
  2 * X ^ 51 + 2 * X ^ 50 + 3 * X ^ 49 + X ^ 48 + X ^ 45 +
  2 * X ^ 43 + X ^ 41 + 2 * X ^ 40 + 2 * X ^ 39 + X ^ 38 +
  X ^ 36 + 3 * X ^ 35 + 2 * X ^ 34 + 3 * X ^ 33 + X ^ 32 +
  2 * X ^ 31 + 3 * X ^ 28 + X ^ 27 + X ^ 26 + 2 * X ^ 25 +
  X ^ 24 + 2 * X ^ 22 + 3 * X ^ 19 + 3 * X ^ 18 + X ^ 16 +
  X ^ 14 + X ^ 13 + 3 * X ^ 12 + 2 * X ^ 11 + 3 * X ^ 9 +
  3 * X ^ 8 + 3 * X ^ 7 + 3 * X ^ 6 + 3 * X ^ 4 + 3 * X ^ 3 +
  X ^ 2 + X + 1

noncomputable def gPoly : Polynomial (ZMod 4) := fPoly

noncomputable def I3 : Ideal (Polynomial (ZMod 4)) := Ideal.span {X ^ 3 - 1}
noncomputable def I63 : Ideal (Polynomial (ZMod 4)) := Ideal.span {X ^ 63 - 1}

noncomputable def tauFirst (v : Fin 3 → ZMod 4) : Polynomial (ZMod 4) :=
  ∑ i : Fin 3, C (v i) * X ^ i.val

noncomputable def tauSecond (v : Fin 63 → ZMod 4) : Polynomial (ZMod 4) :=
  ∑ i : Fin 63, C (v i) * X ^ i.val

noncomputable def codeSet : Set V66 :=
  {v | ∃ p : Polynomial (ZMod 4),
    Ideal.Quotient.mk I3 (tauFirst v.1) = Ideal.Quotient.mk I3 (p * lPoly) ∧
    Ideal.Quotient.mk I63 (tauSecond v.2) =
      Ideal.Quotient.mk I63 (p * (fPoly + 2 * gPoly))}

noncomputable def shiftCoord {n : Nat} [NeZero n] (v : Fin n → ZMod 4) : Fin n → ZMod 4 :=
  fun j => v ((finRotate n).symm j)

noncomputable def shiftBoth (v : V66) : V66 :=
  (shiftCoord v.1, shiftCoord v.2)

noncomputable def genVec : V66 :=
  (fun i => lPoly.coeff i.val, fun i => (3 * fPoly).coeff i.val)

noncomputable def s3Set : Set V66 :=
  {v | ∃ i : Nat, i ≤ 6 ∧ v = (shiftBoth^[i]) genVec}

noncomputable def doubleCyclicHyp : Prop :=
  ∀ v ∈ codeSet, shiftBoth v ∈ codeSet

noncomputable def divHyp : Prop :=
  ∃ q : Polynomial (ZMod 4),
    X ^ 63 - 1 = fPoly * q ∧ (X ^ 3 - 1) ∣ q * lPoly ∧
    fPoly ∣ X ^ 63 - 1 ∧ gPoly ∣ fPoly

noncomputable def leeOf (a : ZMod 4) : Nat :=
  min a.val (4 - a.val)

noncomputable def leeWeight (v : V66) : Nat :=
  (∑ i : Fin 3, leeOf (v.1 i)) + ∑ i : Fin 63, leeOf (v.2 i)

noncomputable def coord66 (v : V66) : Fin 66 → ZMod 4 :=
  fun i => Fin.addCases (motive := fun _ : Fin (3 + 63) => ZMod 4) v.1 v.2 i

noncomputable def grayPix (a : ZMod 4) : ZMod 2 × ZMod 2 :=
  match a.val with
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, 0)
  | _ => (0, 0)

noncomputable def grayMap132 (v : V66) : Fin 132 → ZMod 2 :=
  fun i =>
    if i.val % 2 = 0 then
      (grayPix (coord66 v ⟨i.val / 2, by have hi := i.isLt; omega⟩)).1
    else
      (grayPix (coord66 v ⟨i.val / 2, by have hi := i.isLt; omega⟩)).2

noncomputable def grayCodeSet : Set (Fin 132 → ZMod 2) :=
  grayMap132 '' codeSet

noncomputable def hamDist (x y : Fin 132 → ZMod 2) : Nat :=
  ∑ i : Fin 132, if x i ≠ y i then 1 else 0

noncomputable def binWeight (x : Fin 132 → ZMod 2) : Nat :=
  ∑ i : Fin 132, if x i = 0 then 0 else 1

noncomputable def grayParams : Prop :=
  Nat.card {x : Fin 132 → ZMod 2 // x ∈ grayCodeSet} = 2 ^ 14 ∧
  (∃ x ∈ grayCodeSet, ∃ y ∈ grayCodeSet, x + y ∉ grayCodeSet) ∧
  (∀ x ∈ grayCodeSet, ∀ y ∈ grayCodeSet, x ≠ y → 56 ≤ hamDist x y) ∧
  ∃ x ∈ grayCodeSet, ∃ y ∈ grayCodeSet, x ≠ y ∧ hamDist x y = 56

noncomputable def bestKnownLinearParams : Prop :=
  ∃ L : Submodule (ZMod 2) (Fin 132 → ZMod 2),
    Nat.card {x : Fin 132 → ZMod 2 // x ∈ L} = 2 ^ 14 ∧
    (∀ x ∈ L, x ≠ 0 → 56 ≤ binWeight x) ∧
    ∃ x ∈ L, x ≠ 0 ∧ binWeight x = 56

noncomputable def exp2 (a b : Nat) : Fin 2 →₀ Nat :=
  Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b

noncomputable def leeEnum : MvPolynomial (Fin 2) Nat :=
  ∑ v : V66,
    if v ∈ codeSet then
      MvPolynomial.monomial (exp2 (132 - leeWeight v) (leeWeight v)) 1
    else 0

noncomputable def explicitEnum : MvPolynomial (Fin 2) Nat :=
  MvPolynomial.monomial (exp2 132 0) 1 +
  MvPolynomial.C 1260 * MvPolynomial.monomial (exp2 76 56) 1 +
  MvPolynomial.C 2016 * MvPolynomial.monomial (exp2 74 58) 1 +
  MvPolynomial.C 756 * MvPolynomial.monomial (exp2 72 60) 1 +
  MvPolynomial.C 2079 * MvPolynomial.monomial (exp2 58 64) 1 +
  MvPolynomial.C 4160 * MvPolynomial.monomial (exp2 56 66) 1 +
  MvPolynomial.C 2079 * MvPolynomial.monomial (exp2 54 68) 1 +
  MvPolynomial.C 756 * MvPolynomial.monomial (exp2 50 72) 1 +
  MvPolynomial.C 2016 * MvPolynomial.monomial (exp2 48 74) 1 +
  MvPolynomial.C 1260 * MvPolynomial.monomial (exp2 46 76) 1 +
  MvPolynomial.monomial (exp2 0 132) 1

noncomputable def claim_1 : Prop :=
  (Odd 3 ∧ Odd 63 ∧ doubleCyclicHyp ∧ divHyp) →
  (s3Set ⊆ codeSet ∧
    (∀ v ∈ codeSet, v ∈ Submodule.span (ZMod 4) s3Set) ∧
    Nat.card {v : V66 // v ∈ codeSet} = 4 ^ 7 ∧
    (∀ v ∈ codeSet, v ≠ 0 → 56 ≤ leeWeight v) ∧
    (∃ v ∈ codeSet, v ≠ 0 ∧ leeWeight v = 56) ∧
    grayParams ∧
    bestKnownLinearParams ∧
    leeEnum = explicitEnum)

end Audit.A2504s12
