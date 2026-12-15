import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787s9

noncomputable def zroot (q : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

noncomputable def zcorr2 (A : ℤ → ℤ → ℂ) (L1 L2 : ℕ) (u1 u2 : ℤ) : ℂ :=
  ∑ i ∈ Finset.range L1, ∑ g ∈ Finset.range L2,
    A ((i : ℤ) + u1) ((g : ℤ) + u2) * (starRingEnd ℂ) (A (i : ℤ) (g : ℤ))

def IsZCAP2 (C D : ℤ → ℤ → ℂ) (L1 L2 Z1 Z2 : ℕ) : Prop :=
  zcorr2 C L1 L2 0 0 + zcorr2 D L1 L2 0 0 = 2 * (L1 : ℂ) * (L2 : ℂ) ∧
  ∀ u1 u2 : ℤ, |u1| < (Z1 : ℤ) → |u2| < (Z2 : ℤ) → (u1, u2) ≠ (0, 0) →
    zcorr2 C L1 L2 u1 u2 + zcorr2 D L1 L2 u1 u2 = 0

noncomputable def zcorr1 (A : ℤ → ℂ) (L : ℕ) (u : ℤ) : ℂ :=
  ∑ i ∈ Finset.range L, A ((i : ℤ) + u) * (starRingEnd ℂ) (A (i : ℤ))

def IsZCP1 (A B : ℤ → ℂ) (L Z : ℕ) : Prop :=
  zcorr1 A L 0 + zcorr1 B L 0 = 2 * (L : ℂ) ∧
  ∀ u : ℤ, |u| < (Z : ℤ) → u ≠ 0 → zcorr1 A L u + zcorr1 B L u = 0

def zbit (k l : ℕ) : ℕ := k / 2 ^ l % 2

def yperm (m : ℕ) (π : Equiv.Perm (Fin m)) (y : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  fun l => if h : l - 1 < m then y ((π ⟨l - 1, h⟩).val + 1) else 0

def fbool2 (q m : ℕ) (π : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (x y : ℕ → ZMod 2) : ZMod q :=
  let yp := yperm m π y
  let h2 : ZMod q := ((q / 2 : ℕ) : ZMod q)
  let P : ZMod q := ((x 1).val + (x 2).val + (x 1).val * (x 2).val + (x 1).val * (x 3).val
      + (x 2).val * (x 4).val + (x 1).val * (x 2).val * (x 4).val : ℕ)
  let R : ZMod q := ((x 1).val + (x 4).val + (x 1).val * (x 2).val + (x 2).val * (x 3).val
      + (x 2).val * (x 4).val + (x 3).val * (x 4).val + (x 1).val * (x 4).val
      + (x 1).val * (x 2).val * (x 3).val + (x 1).val * (x 3).val * (x 4).val : ℕ)
  h2 * (∑ l ∈ Finset.Icc 1 (m - 1), ((yp l).val * (yp (l + 1)).val : ZMod q))
    + ∑ l ∈ Finset.Icc 1 m, v l * ((y l).val : ZMod q) + v 0 + h2 * P
    + (h2 * (m : ZMod q) + h2 * ((yp m).val : ZMod q)
        - ((2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 m, v l * ((y l).val : ZMod q)
        - ∑ l ∈ Finset.Icc 1 m, v l - ((2 : ℕ) : ZMod q) * v 0) * R

def sarr2 (q m n : ℕ) (π : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (r c : ℕ) : ZMod q :=
  let k := r * 2 ^ (m - n) + c
  let i := k / 2 ^ m
  let g := k % 2 ^ m
  fbool2 q m π v (fun s => (zbit i (4 - s) : ZMod 2)) (fun l => (zbit g (m - l) : ZMod 2))

def tarr2 (q m n : ℕ) (π : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (r c : ℕ) : ZMod q :=
  let k := r * 2 ^ (m - n) + c
  let g := k % 2 ^ m
  sarr2 q m n π v r c
    + ((q / 2 : ℕ) : ZMod q)
      * ((if h : 0 < m then zbit g (m - ((π ⟨0, h⟩).val + 1)) else 0 : ℕ) : ZMod q)

noncomputable def carr2 (q L1 L2 : ℕ) (a : ℕ → ℕ → ZMod q) : ℤ → ℤ → ℂ :=
  fun i g => if 0 ≤ i ∧ i < (L1 : ℤ) ∧ 0 ≤ g ∧ g < (L2 : ℤ) then
    zroot q ^ (a i.toNat g.toNat).val else 0

noncomputable def carr1 (q L : ℕ) (a : ℕ → ZMod q) : ℤ → ℂ :=
  fun i => if 0 ≤ i ∧ i < (L : ℤ) then zroot q ^ (a i.toNat).val else 0

def claim_1 : Prop :=
  ∀ (q m n : ℕ), 0 < q → Even q → 0 < m → n ≤ m →
    ∀ (π : Equiv.Perm (Fin m)) (v : ℕ → ZMod q),
      IsZCAP2 (carr2 q (14 * 2 ^ n) (2 ^ (m - n)) (sarr2 q m n π v))
        (carr2 q (14 * 2 ^ n) (2 ^ (m - n)) (tarr2 q m n π v))
        (14 * 2 ^ n) (2 ^ (m - n)) (12 * 2 ^ n) (2 ^ (m - n))
      ∧ (14 * 2 ^ n) * (2 ^ (m - n)) = 14 * 2 ^ m
      ∧ (12 * 2 ^ n) * (2 ^ (m - n)) = 12 * 2 ^ m
      ∧ ((12 * 2 ^ n) * (2 ^ (m - n)) : ℚ) / ((14 * 2 ^ n) * (2 ^ (m - n)) : ℚ) = 6 / 7
      ∧ 2 ^ (m - n) = 2 ^ (m - n)
      ∧ (n = m → IsZCP1
          (carr1 q (14 * 2 ^ m) (fun i => sarr2 q m m π v i 0))
          (carr1 q (14 * 2 ^ m) (fun i => tarr2 q m m π v i 0))
          (14 * 2 ^ m) (12 * 2 ^ m))

end Audit.A3787s9
