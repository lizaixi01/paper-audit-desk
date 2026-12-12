import Mathlib

set_option autoImplicit false

namespace Audit.A2504s11

abbrev VecType := (Fin 1 → ZMod 4) × (Fin 23 → ZMod 4)
abbrev GrayType := (Fin 1 → ZMod 2 × ZMod 2) × (Fin 23 → ZMod 2 × ZMod 2)

noncomputable def fPoly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 11 + 3 * Polynomial.X ^ 10 + 2 * Polynomial.X ^ 7 +
  Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
  Polynomial.X ^ 2 + 2 * Polynomial.X + 3

noncomputable def shiftVec (n : ℕ) (v : Fin n → ZMod 4) : Fin n → ZMod 4 :=
  fun i => v ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

noncomputable def cycShift (c : VecType) : VecType :=
  (shiftVec 1 c.1, shiftVec 23 c.2)

noncomputable def genFull : VecType :=
  (fun _ => 1, fun j => (fPoly + 2 * fPoly).coeff j.val)

noncomputable def genPrinted : VecType :=
  (fun _ => 1, fun j => fPoly.coeff j.val)

noncomputable def polyAct (q : Polynomial (ZMod 4)) (c : VecType) : VecType :=
  ∑ i ∈ q.support, q.coeff i • (cycShift^[i] c)

noncomputable def codeSet : Set VecType :=
  {c | ∃ q : Polynomial (ZMod 4), polyAct q genFull = c}

noncomputable def s3Set : Set VecType :=
  ⋃ i : Fin 12, {cycShift^[i.val] genPrinted}

noncomputable def leeWeight (a : ZMod 4) : ℕ :=
  if a = 0 then 0 else if a = 2 then 2 else 1

noncomputable def leeVec (c : VecType) : ℕ :=
  (∑ i : Fin 1, leeWeight (c.1 i)) + ∑ j : Fin 23, leeWeight (c.2 j)

noncomputable def grayBit (a : ZMod 4) : ZMod 2 × ZMod 2 :=
  if a = 0 then (0, 0) else if a = 1 then (0, 1) else if a = 2 then (1, 1) else (1, 0)

noncomputable def grayVec (c : VecType) : GrayType :=
  (fun i => grayBit (c.1 i), fun j => grayBit (c.2 j))

noncomputable def bitDiff (a b : ZMod 2 × ZMod 2) : ℕ :=
  (if a.1 = b.1 then 0 else 1) + (if a.2 = b.2 then 0 else 1)

noncomputable def hamDist (a b : GrayType) : ℕ :=
  (∑ i : Fin 1, bitDiff (a.1 i) (b.1 i)) + ∑ j : Fin 23, bitDiff (a.2 j) (b.2 j)

noncomputable instance : Fintype ↥codeSet :=
  (Set.toFinite codeSet).fintype

noncomputable def enumeratorRHS : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X (0 : Fin 2) ^ 48 +
  12144 * MvPolynomial.X (0 : Fin 2) ^ 36 * MvPolynomial.X (1 : Fin 2) ^ 12 +
  61824 * MvPolynomial.X (0 : Fin 2) ^ 34 * MvPolynomial.X (1 : Fin 2) ^ 14 +
  195063 * MvPolynomial.X (0 : Fin 2) ^ 32 * MvPolynomial.X (1 : Fin 2) ^ 16 +
  1133440 * MvPolynomial.X (0 : Fin 2) ^ 30 * MvPolynomial.X (1 : Fin 2) ^ 18 +
  1445136 * MvPolynomial.X (0 : Fin 2) ^ 28 * MvPolynomial.X (1 : Fin 2) ^ 20 +
  4080384 * MvPolynomial.X (0 : Fin 2) ^ 26 * MvPolynomial.X (1 : Fin 2) ^ 22 +
  2921232 * MvPolynomial.X (0 : Fin 2) ^ 24 * MvPolynomial.X (1 : Fin 2) ^ 24 +
  4080384 * MvPolynomial.X (0 : Fin 2) ^ 22 * MvPolynomial.X (1 : Fin 2) ^ 26 +
  1445136 * MvPolynomial.X (0 : Fin 2) ^ 20 * MvPolynomial.X (1 : Fin 2) ^ 28 +
  1133440 * MvPolynomial.X (0 : Fin 2) ^ 18 * MvPolynomial.X (1 : Fin 2) ^ 30 +
  195063 * MvPolynomial.X (0 : Fin 2) ^ 16 * MvPolynomial.X (1 : Fin 2) ^ 32 +
  61824 * MvPolynomial.X (0 : Fin 2) ^ 14 * MvPolynomial.X (1 : Fin 2) ^ 34 +
  12144 * MvPolynomial.X (0 : Fin 2) ^ 12 * MvPolynomial.X (1 : Fin 2) ^ 36 +
  MvPolynomial.X (1 : Fin 2) ^ 48

def claim_1 : Prop :=
  (Odd 1 ∧ Odd 23 ∧ fPoly.natDegree = 11 ∧ fPoly ∣ Polynomial.X ^ 23 - 1 ∧
    (∃ h : Polynomial (ZMod 4), Polynomial.X ^ 23 - 1 = fPoly * h ∧
      (Polynomial.X ^ 1 - 1) ∣ h) ∧
    (∀ c ∈ codeSet, cycShift c ∈ codeSet)) →
  ((Submodule.span (ZMod 4) s3Set : Set VecType) = codeSet ∧
    Fintype.card ↥codeSet = 4 ^ 12 ∧
    ((∀ c ∈ codeSet, c ≠ 0 → 12 ≤ leeVec c) ∧ ∃ c ∈ codeSet, leeVec c = 12) ∧
    Set.ncard (grayVec '' codeSet) = 2 ^ 24 ∧
    ((∀ c ∈ codeSet, ∀ d ∈ codeSet, c ≠ d → 12 ≤ hamDist (grayVec c) (grayVec d)) ∧
      ∃ c ∈ codeSet, ∃ d ∈ codeSet, c ≠ d ∧ hamDist (grayVec c) (grayVec d) = 12) ∧
    ¬ ∃ S : Submodule (ZMod 2) GrayType, (S : Set GrayType) = grayVec '' codeSet ∧
    (∑ c : ↥codeSet, MvPolynomial.X (0 : Fin 2) ^ (48 - leeVec c.val) *
      MvPolynomial.X (1 : Fin 2) ^ (leeVec c.val)) = enumeratorRHS)

end Audit.A2504s11
