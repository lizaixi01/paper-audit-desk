import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s10

abbrev Rrs (r s : ℕ) : Type :=
  (Polynomial (ZMod 4) ⧸ Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod 4)))) ×
  (Polynomial (ZMod 4) ⧸ Ideal.span ({Polynomial.X ^ s - 1} : Set (Polynomial (ZMod 4))))

noncomputable def quotMk (m : ℕ) (p : Polynomial (ZMod 4)) :
    Polynomial (ZMod 4) ⧸ Ideal.span ({Polynomial.X ^ m - 1} : Set (Polynomial (ZMod 4))) :=
  Ideal.Quotient.mk _ p

noncomputable def polyOfVec {m : ℕ} (c : Fin m → ZMod 4) : Polynomial (ZMod 4) :=
  ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

def splitVec (r s : ℕ) (c : Fin (r + s) → ZMod 4) :
    (Fin r → ZMod 4) × (Fin s → ZMod 4) :=
  (fun i => c ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r s)⟩,
   fun j => c ⟨r + j.1, Nat.add_lt_add_left j.isLt r⟩)

noncomputable def tau (r s : ℕ) (c : (Fin r → ZMod 4) × (Fin s → ZMod 4)) : Rrs r s :=
  (quotMk r (polyOfVec c.1), quotMk s (polyOfVec c.2))

noncomputable def lPoly : Polynomial (ZMod 4) := 1

noncomputable def f2Poly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3

noncomputable def g2Poly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3

noncomputable def codeC : Submodule (Polynomial (ZMod 4)) (Rrs 1 7) :=
  Submodule.span (Polynomial (ZMod 4))
    {(quotMk 1 lPoly, quotMk 7 (f2Poly + 2 * g2Poly))}

noncomputable def S3Set : Set (Rrs 1 7) :=
  { v | ∃ i ∈ Finset.range 4,
    v = ((Polynomial.X : Polynomial (ZMod 4)) ^ i) •
      (quotMk 1 1, quotMk 7 (3 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1)) }

def genMatrix : Matrix (Fin 4) (Fin 8) (ZMod 4) :=
  !![1, 1, 3, 2, 3, 0, 0, 0;
     1, 0, 1, 3, 2, 3, 0, 0;
     1, 0, 0, 1, 3, 2, 3, 0;
     1, 0, 0, 0, 1, 3, 2, 3]

def leeWeightElem (a : ZMod 4) : ℕ :=
  if a = 0 then 0 else if a = 2 then 2 else 1

def leeWeight {n : ℕ} (c : Fin n → ZMod 4) : ℕ :=
  ∑ i : Fin n, leeWeightElem (c i)

def leeDist {n : ℕ} (c₁ c₂ : Fin n → ZMod 4) : ℕ :=
  leeWeight (c₁ - c₂)

def grayElem0 (a : ZMod 4) : ZMod 2 :=
  if a = 2 ∨ a = 3 then 1 else 0

def grayElem1 (a : ZMod 4) : ZMod 2 :=
  if a = 1 ∨ a = 2 then 1 else 0

def grayMap (n : ℕ) (c : Fin n → ZMod 4) : Fin (2 * n) → ZMod 2 :=
  fun k =>
    let idx : Fin n := ⟨k.1 / 2, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 1)).mpr
      (Nat.lt_of_lt_of_le k.isLt (Nat.le_of_eq (Nat.mul_comm 2 n)))⟩
    if k.1 % 2 = 0 then grayElem0 (c idx) else grayElem1 (c idx)

def binHammingDist {m : ℕ} (u v : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

noncomputable def codeVec : Set (Fin 8 → ZMod 4) :=
  { c | tau 1 7 (splitVec 1 7 c) ∈ codeC }

noncomputable def phiCode : Set (Fin 16 → ZMod 2) :=
  (fun c => grayMap 8 c) '' codeVec

open Classical in
noncomputable def leeWeightEnumerator (C : Set (Fin 8 → ZMod 4)) : MvPolynomial (Fin 2) ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin 8 → ZMod 4 => c ∈ C),
    (MvPolynomial.X 0) ^ (16 - leeWeight c) * (MvPolynomial.X 1) ^ (leeWeight c)

def claim_1 : Prop :=
  ((Submodule.span (ZMod 4) S3Set : Set (Rrs 1 7)) = (codeC : Set (Rrs 1 7))) ∧
  (Nat.card ↥codeC = 4 ^ 4) ∧
  (Set.range (fun u : Fin 4 → ZMod 4 => tau 1 7 (splitVec 1 7 (Matrix.vecMul u genMatrix))) =
    (codeC : Set (Rrs 1 7))) ∧
  (IsLeast { d : ℕ | ∃ c₁ ∈ codeVec, ∃ c₂ ∈ codeVec, c₁ ≠ c₂ ∧ d = leeDist c₁ c₂ } 6) ∧
  (Nat.card ↥phiCode = 2 ^ 8) ∧
  (IsLeast { d : ℕ | ∃ u ∈ phiCode, ∃ v ∈ phiCode, u ≠ v ∧ d = binHammingDist u v } 6) ∧
  (¬ ∃ S : Submodule (ZMod 2) (Fin 16 → ZMod 2), (S : Set (Fin 16 → ZMod 2)) = phiCode) ∧
  (∀ D : Set (Fin 16 → ZMod 2),
    (∀ u ∈ D, ∀ v ∈ D, u ≠ v → 6 ≤ binHammingDist u v) → Nat.card ↥D ≤ 2 ^ 8) ∧
  (leeWeightEnumerator codeVec =
    (MvPolynomial.X 0) ^ 16 +
    112 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 6 +
    30 * (MvPolynomial.X 0) ^ 8 * (MvPolynomial.X 1) ^ 8 +
    112 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 10 +
    (MvPolynomial.X 1) ^ 16)

end Audit.A2504s10
