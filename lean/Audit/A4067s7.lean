import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s7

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

def firstBinary (m t : ℕ) (π : ℕ → ℕ) (p : ℕ → ZMod 2) (i : ℕ) : ZMod 2 :=
  let x := fun j => (binaryDigit m i j : ZMod 2)
  (∑ k ∈ Icc 1 (t-1), x (π k) * x (π (k+1))) +
    (∑ k ∈ Icc 1 m, p k * x k) + p 0

def secondBinary (m t : ℕ) (π : ℕ → ℕ) (p : ℕ → ZMod 2) (i : ℕ) : ZMod 2 :=
  firstBinary m t π p i + (binaryDigit m i (π 1) : ZMod 2)

def firstGDJ (q n : ℕ) (π : ℕ → ℕ) (vv : ℕ → ZMod q) (g : ℕ) : ZMod q :=
  let y := fun l => (binaryDigit n g l : ZMod q)
  ((q/2 : ℕ) : ZMod q) * (∑ l ∈ Icc 1 (n-1), y (π l) * y (π (l+1))) +
    (∑ l ∈ Icc 1 n, vv l * y l) + vv 0

def secondGDJ (q n : ℕ) (π : ℕ → ℕ) (vv : ℕ → ZMod q) (g : ℕ) : ZMod q :=
  firstGDJ q n π vv g + ((q/2 : ℕ) : ZMod q) * (binaryDigit n g (π 1) : ZMod q)

def width (t v : ℕ) : ℕ := 2^(t-1) + 2^v

def truncatedLen (m t v : ℕ) (dα : ℕ → ZMod 2) : ℕ :=
  2^(m-1) + (∑ α ∈ Icc (t+1) (m-1), (dα α).val * 2^(α-1)) + 2^v

def exponentS (q n m t : ℕ) (π₁ π₂ : ℕ → ℕ) (p : ℕ → ZMod 2) (vv : ℕ → ZMod q) (g i : ℕ) : ZMod q :=
  let x := fun k => (binaryDigit m i k : ZMod q)
  let y := fun l => (binaryDigit n g l : ZMod q)
  let h : ZMod q := ((q/2 : ℕ) : ZMod q)
  let adjustedV := fun l => (1-2*x (π₁ 1))*vv l
  let adjustedP := fun k => h*((p k).val : ZMod q)
  h * (∑ l ∈ Icc 1 (n-1), y (π₂ l)*y (π₂ (l+1))) +
    (∑ l ∈ Icc 1 n, adjustedV l*y l) +
    h*y (π₂ n)*x (π₁ 1) +
    h * (∑ k ∈ Icc 1 (t-1), x (π₁ k)*x (π₁ (k+1))) +
    (h*(n : ZMod q)-2*vv 0-(∑ l ∈ Icc 1 n, vv l))*x (π₁ 1) +
    (∑ k ∈ Icc 1 m, adjustedP k*x k) + adjustedP 0

noncomputable def arrayS (q n m t : ℕ) (π₁ π₂ : ℕ → ℕ) (p : ℕ → ZMod 2) (vv : ℕ → ZMod q)
    (g i : ℕ) : ℂ :=
  phase q (exponentS q n m t π₁ π₂ p vv g i)

noncomputable def arrayT (q n m t : ℕ) (π₁ π₂ : ℕ → ℕ) (p : ℕ → ZMod 2) (vv : ℕ → ZMod q)
    (g i : ℕ) : ℂ :=
  phase q (exponentS q n m t π₁ π₂ p vv i g +
    ((q/2 : ℕ) : ZMod q) * (binaryDigit n g (π₂ 1) : ZMod q))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (q n m t v : ℕ), 0 < q → Even q → 0 < n → v < t → t < m →
    ∀ (dα : ℕ → ZMod 2) (π₁ π₂ : ℕ → ℕ) (p : ℕ → ZMod 2) (vv : ℕ → ZMod q),
      permutationOn m π₁ → permutationOn n π₂ →
      zcp (2^n) (2^n) (fun g => phase q (firstGDJ q n π₂ vv g))
        (fun g => phase q (secondGDJ q n π₂ vv g)) →
      zcp (truncatedLen m t v dα) (width t v) (fun i => phase 2 (firstBinary m t π₁ p i))
        (fun i => phase 2 (secondBinary m t π₁ p i)) →
      zcap (2^n) (truncatedLen m t v dα) (2^n) (width t v)
        (arrayS q n m t π₁ π₂ p vv) (arrayT q n m t π₁ π₂ p vv)

end Audit.A4067s7
