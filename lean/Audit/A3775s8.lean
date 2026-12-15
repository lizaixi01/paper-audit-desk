import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775s8

noncomputable def xi (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

noncomputable def toC (q : ℕ) (z : ℤ) : ℂ :=
  xi q ^ (z % (q : ℤ)).toNat

def bit (m i k : ℕ) : ℤ :=
  ((i / 2 ^ (m - k)) % 2 : ℕ)

noncomputable def acc (A : ℕ → ℂ) (L : ℕ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ Finset.range (L - u.toNat), A (i + u.toNat) * star (A i)
  else if -(L : ℤ) < u ∧ u < 0 then
    ∑ i ∈ Finset.range (L + u.toNat), A i * star (A (i - u.toNat))
  else 0

def IsZCP (A B : ℕ → ℂ) (L Z : ℕ) : Prop :=
  Z ≤ L ∧
  acc A L 0 + acc B L 0 = ((2 * L : ℕ) : ℂ) ∧
  ∀ u : ℤ, -(Z : ℤ) < u ∧ u < (Z : ℤ) → u ≠ 0 → acc A L u + acc B L u = 0

noncomputable def acc2 (C : ℕ → ℕ → ℂ) (L1 L2 : ℕ) (u1 u2 : ℤ) : ℂ :=
  if 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
    ∑ i ∈ Finset.range (L1 - u1.toNat), ∑ g ∈ Finset.range (L2 - u2.toNat),
      C (i + u1.toNat) (g + u2.toNat) * star (C i g)
  else if 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ -(L2 : ℤ) < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.range (L1 - u1.toNat), ∑ g ∈ Finset.range (L2 + u2.toNat),
      C (i + u1.toNat) g * star (C i (g - u2.toNat))
  else if -(L1 : ℤ) < u1 ∧ u1 < 0 ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
    ∑ i ∈ Finset.range (L1 + u1.toNat), ∑ g ∈ Finset.range (L2 - u2.toNat),
      C i (g + u2.toNat) * star (C (i - u1.toNat) g)
  else if -(L1 : ℤ) < u1 ∧ u1 < 0 ∧ -(L2 : ℤ) < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.range (L1 + u1.toNat), ∑ g ∈ Finset.range (L2 + u2.toNat),
      C i g * star (C (i - u1.toNat) (g - u2.toNat))
  else 0

def IsZCAP (S T : ℕ → ℕ → ℂ) (L1 L2 Z1 Z2 : ℕ) : Prop :=
  acc2 S L1 L2 0 0 + acc2 T L1 L2 0 0 = ((2 * L1 * L2 : ℕ) : ℂ) ∧
  ∀ u1 u2 : ℤ,
    0 ≤ |u1| ∧ |u1| < (Z1 : ℤ) →
    0 ≤ |u2| ∧ |u2| < (Z2 : ℤ) →
    (u1, u2) ≠ (0, 0) →
    acc2 S L1 L2 u1 u2 + acc2 T L1 L2 u1 u2 = 0

def half (q : ℕ) : ℤ := ((q / 2 : ℕ) : ℤ)

def aSeq (i : ℕ) : ℤ :=
  bit 4 i 1 + bit 4 i 2 + bit 4 i 1 * bit 4 i 2 + bit 4 i 1 * bit 4 i 3
    + bit 4 i 2 * bit 4 i 4 + bit 4 i 1 * bit 4 i 2 * bit 4 i 4

def bSeq (i : ℕ) : ℤ :=
  bit 4 i 2 + bit 4 i 4 + bit 4 i 1 * bit 4 i 3 + bit 4 i 2 * bit 4 i 3
    + bit 4 i 3 * bit 4 i 4 + bit 4 i 1 * bit 4 i 4
    + bit 4 i 1 * bit 4 i 2 * bit 4 i 3 + bit 4 i 1 * bit 4 i 2 * bit 4 i 4
    + bit 4 i 1 * bit 4 i 3 * bit 4 i 4

def cFun (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ℤ) (g : ℕ) : ℤ :=
  half q * ∑ l ∈ Finset.Ico 1 m, bit m g (π l) * bit m g (π (l + 1))
    + ∑ l ∈ Finset.Ico 1 (m + 1), v l * bit m g l + v 0

def dFun (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ℤ) (g : ℕ) : ℤ :=
  cFun q m π v g + half q * bit m g (π 1)

def sFun (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ℤ) (i g : ℕ) : ℤ :=
  half q * ∑ l ∈ Finset.Ico 1 m, bit m g (π l) * bit m g (π (l + 1))
    + ∑ l ∈ Finset.Ico 1 (m + 1), v l * bit m g l + v 0
    + half q * aSeq i
    + (half q * bit m g (π m) + half q * (m : ℤ)
        - 2 * ∑ l ∈ Finset.Ico 1 (m + 1), v l * bit m g l
        - ∑ l ∈ Finset.Ico 1 (m + 1), v l - 2 * v 0)
      * (bit 4 i 1 + bit 4 i 4 + bit 4 i 1 * bit 4 i 2
          + bit 4 i 2 * bit 4 i 3 + bit 4 i 2 * bit 4 i 4
          + bit 4 i 3 * bit 4 i 4 + bit 4 i 1 * bit 4 i 4
          + bit 4 i 1 * bit 4 i 2 * bit 4 i 3
          + bit 4 i 1 * bit 4 i 3 * bit 4 i 4)

def tFun (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ℤ) (i g : ℕ) : ℤ :=
  sFun q m π v i g + half q * bit m g (π 1)

def claim_1 : Prop :=
  ∀ (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ℤ),
    0 < q ∧
    1 ≤ m ∧
    (∀ l, 1 ≤ l ∧ l ≤ m → 1 ≤ π l ∧ π l ≤ m) ∧
    (∀ l1 l2, 1 ≤ l1 ∧ l1 ≤ m ∧ 1 ≤ l2 ∧ l2 ≤ m → π l1 = π l2 → l1 = l2) ∧
    (∀ l, 0 ≤ l ∧ l ≤ m → 0 ≤ v l ∧ v l < (q : ℤ)) ∧
    IsZCP (fun i => toC 2 (aSeq i)) (fun i => toC 2 (bSeq i)) 14 12 ∧
    IsZCP (fun g => toC q (cFun q m π v g)) (fun g => toC q (dFun q m π v g))
      (2 ^ m) (2 ^ m) →
    IsZCAP (fun i g => toC q (sFun q m π v i g))
      (fun i g => toC q (tFun q m π v i g)) 14 (2 ^ m) 12 (2 ^ m)

end Audit.A3775s8
