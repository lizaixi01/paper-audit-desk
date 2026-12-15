import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787s7

noncomputable def ξq (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

noncomputable def seqξ (q : ℕ) (L : ℕ) (a : ℕ → ZMod q) : ℕ → ℂ :=
  fun i => if i < L then ξq q ^ (a i).val else 0

noncomputable def arrξ (q : ℕ) (L1 L2 : ℕ) (c : ℕ → ℕ → ZMod q) : ℕ → ℕ → ℂ :=
  fun i g => if i < L1 ∧ g < L2 then ξq q ^ (c i g).val else 0

def ACCF1 (L : ℕ) (A B : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < L then
    ∑ i ∈ Finset.range (L - u.toNat), A (i + u.toNat) * starRingEnd ℂ (B i)
  else if -L < u ∧ u < 0 then
    ∑ i ∈ Finset.range (L - (-u).toNat), A i * starRingEnd ℂ (B (i + (-u).toNat))
  else 0

def AACF1 (L : ℕ) (A : ℕ → ℂ) (u : ℤ) : ℂ := ACCF1 L A A u

def IsZCP1 (L Z : ℕ) (A B : ℕ → ℂ) : Prop :=
  Z ≤ L ∧ AACF1 L A 0 + AACF1 L B 0 = 2 * L ∧
  ∀ u : ℤ, -Z < u → u < Z → u ≠ 0 → AACF1 L A u + AACF1 L B u = 0

def IsGDJ1 (q L : ℕ) (c d : ℕ → ZMod q) : Prop :=
  IsZCP1 L L (seqξ q L c) (seqξ q L d)

def AACF2 (L1 L2 : ℕ) (C : ℕ → ℕ → ℂ) (u1 u2 : ℤ) : ℂ :=
  if 0 ≤ u1 ∧ u1 < L1 ∧ 0 ≤ u2 ∧ u2 < L2 then
    ∑ i ∈ Finset.range (L1 - u1.toNat), ∑ g ∈ Finset.range (L2 - u2.toNat),
      C (i + u1.toNat) (g + u2.toNat) * starRingEnd ℂ (C i g)
  else if 0 ≤ u1 ∧ u1 < L1 ∧ -L2 < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.range (L1 - u1.toNat), ∑ g ∈ Finset.range (L2 - (-u2).toNat),
      C (i + u1.toNat) g * starRingEnd ℂ (C i (g + (-u2).toNat))
  else if -L1 < u1 ∧ u1 < 0 ∧ 0 ≤ u2 ∧ u2 < L2 then
    ∑ i ∈ Finset.range (L1 - (-u1).toNat), ∑ g ∈ Finset.range (L2 - u2.toNat),
      C i (g + u2.toNat) * starRingEnd ℂ (C (i + (-u1).toNat) g)
  else if -L1 < u1 ∧ u1 < 0 ∧ -L2 < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.range (L1 - (-u1).toNat), ∑ g ∈ Finset.range (L2 - (-u2).toNat),
      C i g * starRingEnd ℂ (C (i + (-u1).toNat) (g + (-u2).toNat))
  else 0

def IsZCAP2 (L1 L2 Z1 Z2 : ℕ) (C D : ℕ → ℕ → ℂ) : Prop :=
  AACF2 L1 L2 C 0 0 + AACF2 L1 L2 D 0 0 = 2 * L1 * L2 ∧
  ∀ u1 u2 : ℤ, 0 ≤ |u1| → |u1| < Z1 → 0 ≤ |u2| → |u2| < Z2 → (u1, u2) ≠ (0, 0) →
    AACF2 L1 L2 C u1 u2 + AACF2 L1 L2 D u1 u2 = 0

def bitAt (i l : ℕ) : ℕ := if i.testBit l then 1 else 0

def ivar (m i l : ℕ) : ZMod 2 := (bitAt i (m - l) : ZMod 2)

def gvar (n g l : ℕ) : ZMod 2 := (bitAt g (n - l) : ZMod 2)

def claim_1 : Prop :=
  ∀ (q m n t' v : ℕ) (hq : 0 < q) (hq2 : Even q) (hn : 0 < n)
    (hvt : v < t') (htm : t' < m)
    (π1 π2 dα p : ℕ → ℕ) (vv : ℕ → ZMod q)
    (hπ1 : Set.BijOn π1 (Set.Icc 1 m) (Set.Icc 1 m))
    (hπ2 : Set.BijOn π2 (Set.Icc 1 n) (Set.Icc 1 n))
    (hdα : ∀ α : ℕ, dα α ∈ Finset.range 2)
    (hp : ∀ k : ℕ, k < m → p k ∈ Finset.range 2),
    let L1 : ℕ := 2 ^ (m - 1) + (∑ α ∈ Finset.Icc (t' + 1) (m - 1), dα α * 2 ^ (α - 1)) + 2 ^ v
    let Z1 : ℕ := 2 ^ (t' - 1) + 2 ^ v
    let a : ℕ → ZMod 2 := fun i =>
      (∑ k ∈ Finset.Icc 1 (t' - 1), ivar m i (π1 k) * ivar m i (π1 (k + 1)))
        + (∑ k ∈ Finset.Icc 1 m, (p k : ZMod 2) * ivar m i k) + (p 0 : ZMod 2)
    let b : ℕ → ZMod 2 := fun i => a i + ivar m i (π1 1)
    let c : ℕ → ZMod q := fun g =>
      ((q / 2 : ℕ) : ZMod q) * (∑ l ∈ Finset.Icc 1 (n - 1),
        ((gvar n g (π2 l) * gvar n g (π2 (l + 1))).val : ZMod q))
        + (∑ l ∈ Finset.Icc 1 n, vv l * (gvar n g l).val) + vv 0
    let d : ℕ → ZMod q := fun g => c g + ((q / 2 : ℕ) : ZMod q) * (gvar n g (π2 1)).val
    IsGDJ1 q (2 ^ n) c d →
    IsZCP1 L1 Z1 (seqξ 2 L1 a) (seqξ 2 L1 b) →
    let s : ℕ → ℕ → ZMod q := fun g i =>
      ((q / 2 : ℕ) : ZMod q) * (∑ l ∈ Finset.Icc 1 (n - 1),
        ((gvar n g (π2 l) * gvar n g (π2 (l + 1))).val : ZMod q))
        + (∑ l ∈ Finset.Icc 1 n, ((1 - 2 * (ivar m i (π1 1)).val : ZMod q) * vv l)
            * (gvar n g l).val)
        + ((q / 2 : ℕ) : ZMod q) * ((gvar n g (π2 n)).val * (ivar m i (π1 1)).val : ZMod q)
        + ((q / 2 : ℕ) : ZMod q) * (∑ k ∈ Finset.Icc 1 (t' - 1),
            ((ivar m i (π1 k) * ivar m i (π1 (k + 1))).val : ZMod q))
        + (((q / 2 : ℕ) : ZMod q) * (n : ZMod q) - 2 * vv 0 - ∑ l ∈ Finset.Icc 1 n, vv l)
            * (ivar m i (π1 1)).val
        + (∑ k ∈ Finset.Icc 1 m, (((q / 2 : ℕ) : ZMod q) * (p k : ZMod q)) * (ivar m i k).val)
        + ((q / 2 : ℕ) : ZMod q) * (p 0 : ZMod q)
    let t : ℕ → ℕ → ZMod q := fun g i => s i g + ((q / 2 : ℕ) : ZMod q) * (gvar n g (π2 1)).val
    IsZCAP2 (2 ^ n) L1 (2 ^ n) Z1 (arrξ q (2 ^ n) L1 s) (arrξ q (2 ^ n) L1 t)

end Audit.A3787s7
