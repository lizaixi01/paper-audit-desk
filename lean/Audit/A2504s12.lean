import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s12

abbrev Vec : Type := (Fin 3 → ZMod 4) × (Fin 63 → ZMod 4)

noncomputable def lpoly : Polynomial (ZMod 4) := 1 + Polynomial.X + Polynomial.X ^ 2

noncomputable def f2poly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 56 + 2 * Polynomial.X ^ 55 + 3 * Polynomial.X ^ 54 +
  2 * Polynomial.X ^ 53 + 3 * Polynomial.X ^ 52 + 2 * Polynomial.X ^ 51 +
  2 * Polynomial.X ^ 50 + 3 * Polynomial.X ^ 49 + Polynomial.X ^ 48 +
  Polynomial.X ^ 45 + 2 * Polynomial.X ^ 43 + Polynomial.X ^ 41 +
  2 * Polynomial.X ^ 40 + 2 * Polynomial.X ^ 39 + Polynomial.X ^ 38 +
  Polynomial.X ^ 36 + 3 * Polynomial.X ^ 35 + 2 * Polynomial.X ^ 34 +
  3 * Polynomial.X ^ 33 + Polynomial.X ^ 32 + 2 * Polynomial.X ^ 31 +
  3 * Polynomial.X ^ 28 + Polynomial.X ^ 27 + Polynomial.X ^ 26 +
  2 * Polynomial.X ^ 25 + Polynomial.X ^ 24 + 2 * Polynomial.X ^ 22 +
  3 * Polynomial.X ^ 19 + 3 * Polynomial.X ^ 18 + Polynomial.X ^ 16 +
  Polynomial.X ^ 14 + Polynomial.X ^ 13 + 3 * Polynomial.X ^ 12 +
  2 * Polynomial.X ^ 11 + 3 * Polynomial.X ^ 9 + 3 * Polynomial.X ^ 8 +
  3 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 4 +
  3 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1

noncomputable def redCoeff (n : ℕ) (p : Polynomial (ZMod 4)) (i : Fin n) : ZMod 4 :=
  ∑ k ∈ p.support, if k % n = i.val then p.coeff k else 0

noncomputable def polyVec (n : ℕ) (p : Polynomial (ZMod 4)) : Fin n → ZMod 4 :=
  fun i => redCoeff n p i

noncomputable def genVec : Vec := (polyVec 3 lpoly, polyVec 63 (3 * f2poly))

noncomputable def Cvec : Set Vec :=
  {v | ∃ a : Polynomial (ZMod 4),
    v.1 = polyVec 3 (a * lpoly) ∧ v.2 = polyVec 63 (a * (f2poly + 2 * f2poly))}

def shiftFin (n : ℕ) (v : Fin n → ZMod 4) : Fin n → ZMod 4 :=
  fun i => if i.val = 0 then v ⟨n - 1, by have h := i.2; omega⟩
    else v ⟨i.val - 1, by have h := i.2; omega⟩

def cyclicShift (v : Vec) : Vec := (shiftFin 3 v.1, shiftFin 63 v.2)

def iterShift : ℕ → Vec → Vec
  | 0, v => v
  | k + 1, v => cyclicShift (iterShift k v)

noncomputable def S3set : Set Vec := {y | ∃ i : ℕ, i ≤ 6 ∧ y = iterShift i genVec}

def lee1 (a : ZMod 4) : ℕ :=
  if a = 0 then 0 else if a = 1 then 1 else if a = 2 then 2 else 1

def leeWt (v : Vec) : ℕ :=
  (∑ i : Fin 3, lee1 (v.1 i)) + ∑ j : Fin 63, lee1 (v.2 j)

noncomputable def codeFinset : Finset Vec := by
  classical
  exact Finset.univ.filter (fun v => v ∈ Cvec)

noncomputable def enumC : MvPolynomial (Fin 2) ℤ :=
  ∑ v ∈ codeFinset,
    MvPolynomial.monomial
      (Finsupp.single 0 (132 - leeWt v) + Finsupp.single 1 (leeWt v)) 1

noncomputable def printedEnum : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.monomial (Finsupp.single 0 132) 1 +
  MvPolynomial.monomial (Finsupp.single 0 76 + Finsupp.single 1 56) 1260 +
  MvPolynomial.monomial (Finsupp.single 0 74 + Finsupp.single 1 58) 2016 +
  MvPolynomial.monomial (Finsupp.single 0 72 + Finsupp.single 1 60) 756 +
  MvPolynomial.monomial (Finsupp.single 0 58 + Finsupp.single 1 64) 2079 +
  MvPolynomial.monomial (Finsupp.single 0 56 + Finsupp.single 1 66) 4160 +
  MvPolynomial.monomial (Finsupp.single 0 54 + Finsupp.single 1 68) 2079 +
  MvPolynomial.monomial (Finsupp.single 0 50 + Finsupp.single 1 72) 756 +
  MvPolynomial.monomial (Finsupp.single 0 48 + Finsupp.single 1 74) 2016 +
  MvPolynomial.monomial (Finsupp.single 0 46 + Finsupp.single 1 76) 1260 +
  MvPolynomial.monomial (Finsupp.single 1 132) 1

def coordVal (v : Vec) (k : Fin 66) : ZMod 4 :=
  if h : k.val < 3 then v.1 ⟨k.val, h⟩
  else v.2 ⟨k.val - 3, by have hk := k.2; omega⟩

def grayPair (a : ZMod 4) : ZMod 2 × ZMod 2 :=
  if a = 0 then (0, 0) else if a = 1 then (0, 1) else if a = 2 then (1, 1) else (1, 0)

def grayVec (v : Vec) : Fin 132 → ZMod 2 :=
  fun idx =>
    if idx.val % 2 = 0 then
      (grayPair (coordVal v ⟨idx.val / 2, by have h := idx.2; omega⟩)).1
    else
      (grayPair (coordVal v ⟨idx.val / 2, by have h := idx.2; omega⟩)).2

def grayDist (v w : Vec) : ℕ :=
  ∑ k : Fin 132, if grayVec v k ≠ grayVec w k then 1 else 0

def hamWt132 (y : Fin 132 → ZMod 2) : ℕ :=
  ∑ i : Fin 132, if y i = 0 then 0 else 1

def claim_1 : Prop :=
  (f2poly ∣ (Polynomial.X ^ 63 - 1 : Polynomial (ZMod 4))) ∧
  (∃ q : Polynomial (ZMod 4),
    (Polynomial.X ^ 63 - 1 : Polynomial (ZMod 4)) = f2poly * q ∧
    ((Polynomial.X : Polynomial (ZMod 4)) ^ 3 - 1) ∣ q * lpoly) ∧
  (∀ v : Vec, v ∈ Cvec → cyclicShift v ∈ Cvec) ∧
  ((Submodule.span (ZMod 4) S3set : Set Vec) = Cvec) ∧
  (codeFinset.card = 4 ^ 7) ∧
  (∀ v : Vec, v ∈ Cvec → v ≠ 0 → 56 ≤ leeWt v) ∧
  (∃ v : Vec, v ∈ Cvec ∧ v ≠ 0 ∧ leeWt v = 56) ∧
  (Set.ncard (grayVec '' Cvec) = 2 ^ 14) ∧
  (∀ v w : Vec, v ∈ Cvec → w ∈ Cvec → v ≠ w → 56 ≤ grayDist v w) ∧
  (∃ v w : Vec, v ∈ Cvec ∧ w ∈ Cvec ∧ v ≠ w ∧ grayDist v w = 56) ∧
  (¬ ∃ L : Submodule (ZMod 2) (Fin 132 → ZMod 2),
      (L : Set (Fin 132 → ZMod 2)) = grayVec '' Cvec) ∧
  (∃ L : Submodule (ZMod 2) (Fin 132 → ZMod 2),
      Nat.card L = 2 ^ 14 ∧
      (∀ y : Fin 132 → ZMod 2, y ∈ L → y ≠ 0 → 56 ≤ hamWt132 y) ∧
      (∃ y : Fin 132 → ZMod 2, y ∈ L ∧ y ≠ 0 ∧ hamWt132 y = 56)) ∧
  (enumC = printedEnum)

end Audit.A2504s12
