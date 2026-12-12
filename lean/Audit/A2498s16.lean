import Mathlib

set_option autoImplicit false

namespace Audit.A2498s16

def weightVec {m : Nat} (v : Fin m -> ZMod 3) : Nat :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def gFunc (m k : Nat) (x : Fin m -> ZMod 3) : ZMod 3 :=
  if x ≠ 0 ∧ weightVec x ≤ k then 1 else 0

def dotVec {m : Nat} (v x : Fin m -> ZMod 3) : ZMod 3 :=
  ∑ i, v i * x i

def codeSet (m k : Nat) : Set ({v : Fin m -> ZMod 3 // v ≠ 0} -> ZMod 3) :=
  {c | ∃ u : ZMod 3, ∃ v : Fin m -> ZMod 3,
    ∀ x : {v : Fin m -> ZMod 3 // v ≠ 0},
      c x = u * gFunc m k x.1 + dotVec v x.1}

def nonzeroWeights {ι : Type} [Fintype ι] (C : Set (ι -> ZMod 3)) : Set Nat :=
  {w | ∃ c ∈ C, c ≠ 0 ∧
    (Finset.univ.filter fun x => c x ≠ 0).card = w}

def IsLinearCode {m : Nat}
    (C : Set ({v : Fin m -> ZMod 3 // v ≠ 0} -> ZMod 3)) : Prop :=
  ∃ S : Submodule (ZMod 3) ({v : Fin m -> ZMod 3 // v ≠ 0} -> ZMod 3),
    ∀ c, c ∈ S ↔ c ∈ C

def HasWeightCount (m k t : Nat) : Prop :=
  IsLinearCode (codeSet m k) ∧ (nonzeroWeights (codeSet m k)).ncard = t

def binomRat (x : ℚ) (j : Nat) : ℚ :=
  (∏ i ∈ Finset.range j, (x - (i : ℚ))) / (Nat.factorial j : ℚ)

def krawRat (t : Nat) (x : ℚ) (m : Nat) : ℚ :=
  ∑ j ∈ Finset.range (t + 1),
    (-1 : ℚ) ^ j * (2 : ℚ) ^ (t - j) * binomRat x j *
      binomRat ((m : ℚ) - x) (t - j)

def psiRat (k : Nat) (x : ℚ) (m : Nat) : ℚ :=
  ∑ t ∈ Finset.range (k + 1), krawRat t x m

def claim_1 : Prop :=
  (∀ m k : Nat, 1 ≤ k -> k ≤ m ->
    IsLinearCode (codeSet m k) ∧
      (nonzeroWeights (codeSet m k)).ncard ≤ m + 2) ∧
  (∀ x : ℚ, psiRat 2 x 5 = 9 * x ^ 2 / 2 - 63 * x / 2 + 51) ∧
  (∀ x : ℚ, x = 2 ∨ x = 5 -> psiRat 2 x 5 = 6) ∧
  (∀ x : ℚ, x = 3 ∨ x = 4 -> psiRat 2 x 5 = -3) ∧
  HasWeightCount 7 2 5 ∧
  (∀ x y : Nat, 1 ≤ x -> x ≤ 7 -> 1 ≤ y -> y ≤ 7 -> x ≠ y ->
    psiRat 2 (x : ℚ) 7 ≠ psiRat 2 (y : ℚ) 7) ∧
  HasWeightCount 7 2 9

end Audit.A2498s16
