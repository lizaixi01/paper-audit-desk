import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s9

open Finset
open scoped Classical

noncomputable def phase (q : ℕ) (z : ZMod q) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))) ^ z.val

def binaryDigit (width index position : ℕ) : ℕ :=
  index / 2^(width-position) % 2

def permutationOn (m : ℕ) (π : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 1 m, π i ∈ Icc 1 m) ∧
  ∀ i ∈ Icc 1 m, ∀ j ∈ Icc 1 m, π i = π j → i = j

noncomputable def acf1 (L : ℕ) (A : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ range (L-u.toNat), A (i+u.toNat) * star (A i)
  else if -(L : ℤ) < u ∧ u < 0 then
    ∑ i ∈ range (L-(-u).toNat), A i * star (A (i+(-u).toNat))
  else 0

noncomputable def acf2 (L M : ℕ) (A : ℕ → ℕ → ℂ) (u v : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) ∧ 0 ≤ v ∧ v < (M : ℤ) then
    ∑ i ∈ range (L-u.toNat), ∑ j ∈ range (M-v.toNat), A (i+u.toNat) (j+v.toNat) * star (A i j)
  else if 0 ≤ u ∧ u < (L : ℤ) ∧ -(M : ℤ) < v ∧ v < 0 then
    ∑ i ∈ range (L-u.toNat), ∑ j ∈ range (M-(-v).toNat), A (i+u.toNat) j * star (A i (j+(-v).toNat))
  else if -(L : ℤ) < u ∧ u < 0 ∧ 0 ≤ v ∧ v < (M : ℤ) then
    ∑ i ∈ range (L-(-u).toNat), ∑ j ∈ range (M-v.toNat), A i (j+v.toNat) * star (A (i+(-u).toNat) j)
  else if -(L : ℤ) < u ∧ u < 0 ∧ -(M : ℤ) < v ∧ v < 0 then
    ∑ i ∈ range (L-(-u).toNat), ∑ j ∈ range (M-(-v).toNat), A i j * star (A (i+(-u).toNat) (j+(-v).toNat))
  else 0

def zcp (L Z : ℕ) (A B : ℕ → ℂ) : Prop :=
  (∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 → acf1 L A u + acf1 L B u = 0) ∧
    Z ≤ L ∧ acf1 L A 0 + acf1 L B 0 = 2 * (L : ℂ)

def zcap (L M Z W : ℕ) (A B : ℕ → ℕ → ℂ) : Prop :=
  (∀ u v : ℤ, |u| < (Z : ℤ) → |v| < (W : ℤ) → ¬ (u = 0 ∧ v = 0) →
    acf2 L M A u v + acf2 L M B u v = 0) ∧
  acf2 L M A 0 0 + acf2 L M B 0 0 = 2 * (L : ℂ) * (M : ℂ)

def firstPoly (q i : ℕ) : ZMod q :=
  let x := fun j => (binaryDigit 4 i j : ZMod q)
  x 1 + x 2 + x 1*x 2 + x 1*x 3 + x 2*x 4 + x 1*x 2*x 4

def differencePoly (q i : ℕ) : ZMod q :=
  let x := fun j => (binaryDigit 4 i j : ZMod q)
  x 1 + x 4 + x 1*x 2 + x 2*x 3 + x 2*x 4 + x 3*x 4 + x 1*x 4 +
    x 1*x 2*x 3 + x 1*x 3*x 4

def exponentF (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ZMod q) (i g : ℕ) : ZMod q :=
  let h : ZMod q := ((q / 2 : ℕ) : ZMod q)
  let y := fun l => (binaryDigit m g l : ZMod q)
  let lin := ∑ l ∈ Icc 1 m, v l * y l
  h * (∑ l ∈ Icc 1 (m-1), y (π l) * y (π (l+1))) + lin + v 0 +
    h * firstPoly q i +
    (h * (m : ZMod q) + h * y (π m) - 2*lin - (∑ l ∈ Icc 1 m, v l) - 2 * v 0) *
      differencePoly q i

noncomputable def sequenceS (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ZMod q) (j : ℕ) : ℂ :=
  phase q (exponentF q m π v (j / 2^m) (j % 2^m))

noncomputable def sequenceT (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ZMod q) (j : ℕ) : ℂ :=
  phase q (exponentF q m π v (j / 2^m) (j % 2^m) +
    ((q / 2 : ℕ) : ZMod q) * (binaryDigit m (j % 2^m) (π 1) : ZMod q))

def toArray (M : ℕ) (s : ℕ → ℂ) (r c : ℕ) : ℂ := s (r*M+c)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (q m n : ℕ), 0 < q → Even q → 0 < m → n ≤ m →
    ∀ (π : ℕ → ℕ) (v : ℕ → ZMod q), permutationOn m π →
      let S := sequenceS q m π v
      let T := sequenceT q m π v
      zcap (14*2^n) (2^(m-n)) (12*2^n) (2^(m-n)) (toArray (2^(m-n)) S) (toArray (2^(m-n)) T) ∧
      (n = m → zcp (14*2^m) (12*2^m) S T)

end Audit.A4067s9
