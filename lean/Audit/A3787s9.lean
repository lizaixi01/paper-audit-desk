import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787s9

noncomputable def xi (q : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

noncomputable def zseq (q L : ℕ) (a : ℕ → ZMod q) : ℕ → ℂ :=
  fun i => xi q ^ (a i).val

noncomputable def zarray (q L₁ L₂ : ℕ) (c : ℕ → ℕ → ZMod q) : ℕ → ℕ → ℂ :=
  fun i g => xi q ^ (c i g).val

def accf1 (L : ℕ) (A B : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ Finset.range (L - u.toNat), A (i + u.toNat) * starRingEnd ℂ (B i)
  else if -(L : ℤ) < u ∧ u < 0 then
    ∑ i ∈ Finset.range (L - (-u).toNat), A i * starRingEnd ℂ (B (i + (-u).toNat))
  else 0

def aacf1 (L : ℕ) (A : ℕ → ℂ) (u : ℤ) : ℂ := accf1 L A A u

def IsZCP (L Z : ℕ) (A B : ℕ → ℂ) : Prop :=
  Z ≤ L ∧
  (∀ u : ℤ, -((Z : ℤ)) < u ∧ u < (Z : ℤ) →
    aacf1 L A u + aacf1 L B u = if u = 0 then (2 * (L : ℂ)) else 0)

def accf2 (L₁ L₂ : ℕ) (C D : ℕ → ℕ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  if 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) ∧ 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
    ∑ i ∈ Finset.range (L₁ - u₁.toNat), ∑ g ∈ Finset.range (L₂ - u₂.toNat),
      D (i + u₁.toNat) (g + u₂.toNat) * starRingEnd ℂ (D i g)
  else if 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) ∧ -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
    ∑ i ∈ Finset.range (L₁ - u₁.toNat), ∑ g ∈ Finset.range (L₂ - (-u₂).toNat),
      D (i + u₁.toNat) g * starRingEnd ℂ (D i (g + (-u₂).toNat))
  else if -(L₁ : ℤ) < u₁ ∧ u₁ < 0 ∧ 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
    ∑ i ∈ Finset.range (L₁ - (-u₁).toNat), ∑ g ∈ Finset.range (L₂ - u₂.toNat),
      D i (g + u₂.toNat) * starRingEnd ℂ (D (i + (-u₁).toNat) g)
  else if -(L₁ : ℤ) < u₁ ∧ u₁ < 0 ∧ -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
    ∑ i ∈ Finset.range (L₁ - (-u₁).toNat), ∑ g ∈ Finset.range (L₂ - (-u₂).toNat),
      D i g * starRingEnd ℂ (D (i + (-u₁).toNat) (g + (-u₂).toNat))
  else 0

def aacf2 (L₁ L₂ : ℕ) (C : ℕ → ℕ → ℂ) (u₁ u₂ : ℤ) : ℂ := accf2 L₁ L₂ C C u₁ u₂

def IsZCAP (L₁ L₂ Z₁ Z₂ : ℕ) (C D : ℕ → ℕ → ℂ) : Prop :=
  (∀ u₁ u₂ : ℤ, -((Z₁ : ℤ)) < u₁ ∧ u₁ < (Z₁ : ℤ) ∧ -((Z₂ : ℤ)) < u₂ ∧ u₂ < (Z₂ : ℤ) →
    aacf2 L₁ L₂ C u₁ u₂ + aacf2 L₁ L₂ D u₁ u₂ =
      if u₁ = 0 ∧ u₂ = 0 then 2 * ((L₁ : ℂ) * (L₂ : ℂ)) else 0)

def bit (m i l : ℕ) : ℕ := (i / 2 ^ (m - l)) % 2

def fThm2 (q m : ℕ) (v : ℕ → ZMod q) (π : ℕ → ℕ) (x y : ℕ → ℕ) : ZMod q :=
  (((q / 2 : ℕ) : ZMod q) *
      ((∑ l ∈ Finset.Icc 1 (m - 1), y (π l) * y (π (l + 1)) : ℕ) : ZMod q)
    + ∑ l ∈ Finset.Icc 1 m, v l * ((y l : ZMod q)) + v 0
    + ((q / 2 : ℕ) : ZMod q) *
        ((x 1 + x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 4 + x 1 * x 2 * x 4 : ℕ) : ZMod q)
    + (((q / 2 : ℕ) : ZMod q) * (m : ZMod q)
        + ((q / 2 : ℕ) : ZMod q) * (y (π m) : ZMod q)
        - 2 * ∑ l ∈ Finset.Icc 1 m, v l * (y l : ZMod q)
        - ∑ l ∈ Finset.Icc 1 m, v l - 2 * v 0) *
        ((x 1 + x 4 + x 1 * x 2 + x 2 * x 3 + x 2 * x 4 + x 3 * x 4
          + x 1 * x 4 + x 1 * x 2 * x 3 + x 1 * x 3 * x 4 : ℕ) : ZMod q))

def sArr (q m n : ℕ) (v : ℕ → ZMod q) (π : ℕ → ℕ) : ℕ → ℕ → ZMod q :=
  fun r c => fThm2 q m v π (fun j => bit 4 (r / 2 ^ n) j)
    (fun l => bit m ((r % 2 ^ n) * 2 ^ (m - n) + c) l)

def tArr (q m n : ℕ) (v : ℕ → ZMod q) (π : ℕ → ℕ) : ℕ → ℕ → ZMod q :=
  fun r c => sArr q m n v π r c
    + ((q / 2 : ℕ) : ZMod q) * (bit m ((r % 2 ^ n) * 2 ^ (m - n) + c) (π 1) : ZMod q)

def claim_1 : Prop :=
  ∀ (q : ℕ) (hq : 0 < q) (hqe : Even q) (m : ℕ) (hm : 1 ≤ m) (π : ℕ → ℕ)
    (hπ : ∀ l ∈ Finset.Icc 1 m, π l ∈ Finset.Icc 1 m)
    (hπinj : ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, π a = π b → a = b)
    (v : ℕ → ZMod q) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 4) (n : ℕ) (hn : n ≤ m),
    IsZCAP (14 * 2 ^ n) (2 ^ (m - n)) (12 * 2 ^ n) (2 ^ (m - n))
      (zarray q (14 * 2 ^ n) (2 ^ (m - n)) (sArr q m n v π))
      (zarray q (14 * 2 ^ n) (2 ^ (m - n)) (tArr q m n v π))
    ∧ (14 * 2 ^ n) * (2 ^ (m - n)) = 14 * 2 ^ m
    ∧ (12 * 2 ^ n) * (2 ^ (m - n)) = 12 * 2 ^ m
    ∧ ((12 * 2 ^ n : ℚ) * (2 ^ (m - n) : ℚ)) / ((14 * 2 ^ n : ℚ) * (2 ^ (m - n) : ℚ)) = 6 / 7
    ∧ 2 ^ (m - n) = 2 ^ (m - n)
    ∧ (n = m →
      IsZCP (14 * 2 ^ m) (12 * 2 ^ m)
        (zseq q (14 * 2 ^ m) (fun i => sArr q m n v π i 0))
        (zseq q (14 * 2 ^ m) (fun i => tArr q m n v π i 0)))

end Audit.A3787s9
