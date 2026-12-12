import Mathlib

set_option autoImplicit false

namespace Audit.A2504s10

def leeW (a : ZMod 4) : Nat :=
  if a = 0 then 0 else if a = 2 then 2 else 1

def shift1 (v : Fin 1 → ZMod 4) : Fin 1 → ZMod 4 :=
  fun i => v ⟨(i.val + 0) % 1, Nat.mod_lt _ (by norm_num)⟩

def shift7 (v : Fin 7 → ZMod 4) : Fin 7 → ZMod 4 :=
  fun i => v ⟨(i.val + 6) % 7, Nat.mod_lt _ (by norm_num)⟩

def shiftPair (p : (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :
    (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4) :=
  (shift1 p.1, shift7 p.2)

noncomputable def lpoly : Polynomial (ZMod 4) := 1

noncomputable def f2poly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3

noncomputable def g2poly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3

def basePair : (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4) :=
  (fun _ => 1, ![1, 3, 2, 3, 0, 0, 0])

def flattenPair (p : (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) : Fin 8 → ZMod 4 :=
  Fin.append p.1 p.2

def pairW (p : (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) : Nat :=
  ∑ i, leeW (flattenPair p i)

def allShifts : Set ((Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :=
  {p | ∃ i : Nat, p = shiftPair^[i] basePair}

def S3set : Set ((Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :=
  Set.range fun i : Fin 4 => shiftPair^[i.val] basePair

noncomputable def doubleCode : Submodule (ZMod 4) ((Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :=
  Submodule.span (ZMod 4) allShifts

noncomputable def quaternaryKerdock3 :
    Submodule (ZMod 4) ((Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :=
  Submodule.span (ZMod 4) S3set

def Gmat : Matrix (Fin 4) (Fin 8) (ZMod 4) :=
  ![![1, 1, 3, 2, 3, 0, 0, 0],
    ![1, 0, 1, 3, 2, 3, 0, 0],
    ![1, 0, 0, 1, 3, 2, 3, 0],
    ![1, 0, 0, 0, 1, 3, 2, 3]]

def gray1 (a : ZMod 4) : Fin 2 → ZMod 2 :=
  if a = 0 then ![0, 0]
  else if a = 1 then ![0, 1]
  else if a = 2 then ![1, 1]
  else ![1, 0]

def grayVec (v : Fin 8 → ZMod 4) : Fin 16 → ZMod 2 :=
  fun k =>
    gray1 (v ⟨k.val / 2, by have h := k.isLt; omega⟩)
      ⟨k.val % 2, by have h := k.isLt; omega⟩

def grayPair (p : (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) : Fin 16 → ZMod 2 :=
  grayVec (flattenPair p)

def grayImage : Set (Fin 16 → ZMod 2) :=
  {u | ∃ p, p ∈ doubleCode ∧ u = grayPair p}

def hamDist (u v : Fin 16 → ZMod 2) : Nat :=
  ∑ k, if u k = v k then 0 else 1

def claim_1 : Prop :=
  (lpoly = 1 ∧
    f2poly = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3 ∧
    g2poly = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3) ∧
  (f2poly + 2 * g2poly =
    3 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1) ∧
  (basePair.1 = (fun _ => 1) ∧
    basePair.2 = ![1, 3, 2, 3, 0, 0, 0]) ∧
  (g2poly ∣ f2poly ∧
    f2poly ∣ (Polynomial.X ^ 7 - 1) ∧
    ∃ q : Polynomial (ZMod 4),
      Polynomial.X ^ 7 - 1 = g2poly * q ∧
      (Polynomial.X ^ 1 - 1) ∣ q * lpoly) ∧
  (∀ p ∈ doubleCode, shiftPair p ∈ doubleCode) ∧
  (Submodule.span (ZMod 4) S3set = doubleCode) ∧
  (Nat.card ↥doubleCode = 4 ^ 4) ∧
  (∀ i : Fin 4,
    (fun j : Fin 8 => Gmat i j) =
      flattenPair (shiftPair^[i.val] basePair)) ∧
  ((∀ p ∈ doubleCode, p ≠ 0 → 6 ≤ pairW p) ∧
    ∃ p ∈ doubleCode, p ≠ 0 ∧ pairW p = 6) ∧
  (Nat.card ↥grayImage = 2 ^ 8) ∧
  ((∀ u ∈ grayImage, ∀ v ∈ grayImage, u ≠ v → 6 ≤ hamDist u v) ∧
    ∃ u ∈ grayImage, ∃ v ∈ grayImage, u ≠ v ∧ hamDist u v = 6) ∧
  (¬ ∃ t : Submodule (ZMod 2) (Fin 16 → ZMod 2),
    ∀ u : Fin 16 → ZMod 2, u ∈ t ↔ u ∈ grayImage) ∧
  (∀ s : Set (Fin 16 → ZMod 2),
    (∀ u ∈ s, ∀ v ∈ s, u ≠ v → 6 ≤ hamDist u v) →
    Nat.card ↥s ≤ 2 ^ 8) ∧
  (∀ x y : ℤ,
    ((Nat.card {p // p ∈ doubleCode ∧ pairW p = 0} : ℤ) * x ^ 16 +
      (Nat.card {p // p ∈ doubleCode ∧ pairW p = 6} : ℤ) * x ^ 2 * y ^ 6 +
      (Nat.card {p // p ∈ doubleCode ∧ pairW p = 8} : ℤ) * x ^ 8 * y ^ 8 +
      (Nat.card {p // p ∈ doubleCode ∧ pairW p = 10} : ℤ) * x ^ 2 * y ^ 10 +
      (Nat.card {p // p ∈ doubleCode ∧ pairW p = 16} : ℤ) * y ^ 16) =
      x ^ 16 + 112 * x ^ 2 * y ^ 6 + 30 * x ^ 8 * y ^ 8 +
        112 * x ^ 2 * y ^ 10 + y ^ 16) ∧
  (∀ w : Nat,
    w = 0 ∨ w = 6 ∨ w = 8 ∨ w = 10 ∨ w = 16 ∨
      Nat.card {p // p ∈ doubleCode ∧ pairW p = w} = 0) ∧
  (doubleCode = quaternaryKerdock3)

end Audit.A2504s10
