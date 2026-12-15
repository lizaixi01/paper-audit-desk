import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775s8

open Complex Finset

noncomputable def xiQ (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

def bitPos (m g pos : ℕ) : ℕ :=
  g / 2 ^ (m - 1 - pos) % 2

def permPos {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  if h : k < m then (τ ⟨k, h⟩).val else 0

def bitQ (q m g pos : ℕ) : ZMod q :=
  (bitPos m g pos : ZMod q)

def aPolyQ (q i : ℕ) : ZMod q :=
  let x1 : ZMod q := bitQ q 4 i 0
  let x2 : ZMod q := bitQ q 4 i 1
  let x3 : ZMod q := bitQ q 4 i 2
  let x4 : ZMod q := bitQ q 4 i 3
  x1 + x2 + x1 * x2 + x1 * x3 + x2 * x4 + x1 * x2 * x4

def bPolyPrintQ (q i : ℕ) : ZMod q :=
  let x1 : ZMod q := bitQ q 4 i 0
  let x2 : ZMod q := bitQ q 4 i 1
  let x3 : ZMod q := bitQ q 4 i 2
  let x4 : ZMod q := bitQ q 4 i 3
  x1 + x4 + x1 * x2 + x2 * x3 + x2 * x4 + x3 * x4 + x1 * x4 + x1 * x2 * x3 + x1 * x3 * x4

def aSeq (i : ℕ) : ZMod 2 :=
  let x1 : ZMod 2 := bitQ 2 4 i 0
  let x2 : ZMod 2 := bitQ 2 4 i 1
  let x3 : ZMod 2 := bitQ 2 4 i 2
  let x4 : ZMod 2 := bitQ 2 4 i 3
  x1 + x2 + x1 * x2 + x1 * x3 + x2 * x4 + x1 * x2 * x4

def bSeq (i : ℕ) : ZMod 2 :=
  let x1 : ZMod 2 := bitQ 2 4 i 0
  let x2 : ZMod 2 := bitQ 2 4 i 1
  let x3 : ZMod 2 := bitQ 2 4 i 2
  let x4 : ZMod 2 := bitQ 2 4 i 3
  x2 + x4 + x1 * x3 + x2 * x3 + x3 * x4 + x1 * x4 + x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4

def halfQ (q : ℕ) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q)

def cSeq {q m : ℕ} (τ : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (g : ℕ) : ZMod q :=
  halfQ q * (∑ k ∈ Finset.range (m - 1),
      bitQ q m g (permPos τ k) * bitQ q m g (permPos τ (k + 1)))
    + (∑ l ∈ Finset.range m, v (l + 1) * bitQ q m g l)
    + v 0

def dSeq {q m : ℕ} (τ : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (g : ℕ) : ZMod q :=
  cSeq τ v g + halfQ q * bitQ q m g (permPos τ 0)

def coeffS {q m : ℕ} (τ : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (g : ℕ) : ZMod q :=
  halfQ q * bitQ q m g (permPos τ (m - 1))
    + halfQ q * (m : ZMod q)
    - 2 * (∑ l ∈ Finset.range m, v (l + 1) * bitQ q m g l)
    - (∑ l ∈ Finset.range m, v (l + 1))
    - 2 * v 0

def sArr {q m : ℕ} (τ : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (i g : ℕ) : ZMod q :=
  halfQ q * (∑ k ∈ Finset.range (m - 1),
      bitQ q m g (permPos τ k) * bitQ q m g (permPos τ (k + 1)))
    + (∑ l ∈ Finset.range m, v (l + 1) * bitQ q m g l)
    + v 0
    + halfQ q * aPolyQ q i
    + coeffS τ v g * bPolyPrintQ q i

def tArr {q m : ℕ} (τ : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (i g : ℕ) : ZMod q :=
  sArr τ v i g + halfQ q * bitQ q m g (permPos τ 0)

noncomputable def seqOf {q : ℕ} (f : ℕ → ZMod q) : ℕ → ℂ :=
  fun i => (xiQ q) ^ (f i).val

noncomputable def arrOf {q : ℕ} (f : ℕ → ℕ → ZMod q) : ℕ → ℕ → ℂ :=
  fun i g => (xiQ q) ^ (f i g).val

def rho1 (A B : ℕ → ℂ) (L : ℕ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ Finset.range (L - u.toNat), A (i + u.toNat) * (starRingEnd ℂ) (B i)
  else if u < 0 ∧ -(L : ℤ) < u then
    ∑ i ∈ Finset.range (L - (-u).toNat), A i * (starRingEnd ℂ) (B (i + (-u).toNat))
  else 0

def rho2 (C D : ℕ → ℕ → ℂ) (L1 L2 : ℕ) (u1 u2 : ℤ) : ℂ :=
  if 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
    ∑ i ∈ Finset.range (L1 - u1.toNat),
      ∑ g ∈ Finset.range (L2 - u2.toNat),
        D (i + u1.toNat) (g + u2.toNat) * (starRingEnd ℂ) (D i g)
  else if 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ u2 < 0 ∧ -(L2 : ℤ) < u2 then
    ∑ i ∈ Finset.range (L1 - u1.toNat),
      ∑ g ∈ Finset.range (L2 - (-u2).toNat),
        D (i + u1.toNat) g * (starRingEnd ℂ) (D i (g + (-u2).toNat))
  else if u1 < 0 ∧ -(L1 : ℤ) < u1 ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
    ∑ i ∈ Finset.range (L1 - (-u1).toNat),
      ∑ g ∈ Finset.range (L2 - u2.toNat),
        D i (g + u2.toNat) * (starRingEnd ℂ) (D (i + (-u1).toNat) g)
  else if u1 < 0 ∧ -(L1 : ℤ) < u1 ∧ u2 < 0 ∧ -(L2 : ℤ) < u2 then
    ∑ i ∈ Finset.range (L1 - (-u1).toNat),
      ∑ g ∈ Finset.range (L2 - (-u2).toNat),
        D i g * (starRingEnd ℂ) (D (i + (-u1).toNat) (g + (-u2).toNat))
  else 0

def IsZCP (A B : ℕ → ℂ) (L Z : ℕ) : Prop :=
  Z ≤ L ∧ ∀ u : ℤ, -(Z : ℤ) < u ∧ u < (Z : ℤ) →
    rho1 A A L u + rho1 B B L u = if u = 0 then (2 * L : ℂ) else 0

def IsZCAP (C D : ℕ → ℕ → ℂ) (L1 L2 Z1 Z2 : ℕ) : Prop :=
  ∀ u1 u2 : ℤ, |u1| < (Z1 : ℤ) ∧ |u2| < (Z2 : ℤ) →
    rho2 C C L1 L2 u1 u2 + rho2 D D L1 L2 u1 u2 =
      if u1 = 0 ∧ u2 = 0 then (2 * L1 * L2 : ℂ) else 0

def claim_1 : Prop :=
  ∀ (q m : ℕ), 0 < q →
    ∀ (τ : Equiv.Perm (Fin m)),
    ∀ (v : ℕ → ZMod q),
      IsZCP (seqOf (cSeq τ v)) (seqOf (dSeq τ v)) (2 ^ m) (2 ^ m) →
      IsZCP (seqOf aSeq) (seqOf bSeq) 14 12 →
      (∀ i ∈ Finset.range 14, ∀ g ∈ Finset.range (2 ^ m),
        sArr τ v i g =
          halfQ q * (∑ k ∈ Finset.range (m - 1),
              bitQ q m g (permPos τ k) * bitQ q m g (permPos τ (k + 1)))
            + (∑ l ∈ Finset.range m, v (l + 1) * bitQ q m g l)
            + v 0
            + halfQ q * aPolyQ q i
            + coeffS τ v g * bPolyPrintQ q i)
      ∧ (∀ i ∈ Finset.range 14, ∀ g ∈ Finset.range (2 ^ m),
          tArr τ v i g = sArr τ v i g + halfQ q * bitQ q m g (permPos τ 0))
      ∧ IsZCAP (arrOf (sArr τ v)) (arrOf (tArr τ v)) 14 (2 ^ m) 12 (2 ^ m)

end Audit.A3775s8
