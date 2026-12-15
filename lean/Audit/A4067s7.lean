import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s7

def digitAt (width index place : ℕ) : ℚ :=
  ((index / 2 ^ (width - place)) % 2 : ℕ)

def residueEq (q : ℕ) (x y : ℚ) : Prop :=
  ∃ z : ℤ, x - y = (q : ℚ) * z

noncomputable def phaseAt (q x : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (q : ℂ))

noncomputable def seqCorr (q L : ℕ) (a : ℕ → Fin q) (u : ℤ) : ℂ :=
  ∑ j ∈ Finset.range (L - u.natAbs),
    phaseAt q (a (j + u.toNat)).val *
      star (phaseAt q (a (j + (-u).toNat)).val)

noncomputable def arrayCorr (q rows cols : ℕ)
    (a : ℕ → ℕ → Fin q) (u w : ℤ) : ℂ :=
  ∑ j ∈ Finset.range (rows - u.natAbs),
    ∑ k ∈ Finset.range (cols - w.natAbs),
      phaseAt q (a (j + u.toNat) (k + w.toNat)).val *
        star (phaseAt q (a (j + (-u).toNat) (k + (-w).toNat)).val)

def sequencePair (q L Z : ℕ) (a b : ℕ → Fin q) : Prop :=
  Z ≤ L ∧
  seqCorr q L a 0 + seqCorr q L b 0 = 2 * (L : ℂ) ∧
  ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 →
    seqCorr q L a u + seqCorr q L b u = 0

def arrayPair (q rows cols zrows zcols : ℕ)
    (s t : ℕ → ℕ → Fin q) : Prop :=
  arrayCorr q rows cols s 0 0 + arrayCorr q rows cols t 0 0 =
      2 * (rows : ℂ) * (cols : ℂ) ∧
  ∀ u w : ℤ, |u| < (zrows : ℤ) → |w| < (zcols : ℤ) →
    (u ≠ 0 ∨ w ≠ 0) →
    arrayCorr q rows cols s u w + arrayCorr q rows cols t u w = 0

def chainValue (width count : ℕ) (perm : ℕ → ℕ) (i : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 (count - 1),
    digitAt width i (perm k) * digitAt width i (perm (k + 1))

def linearValue (width : ℕ) (coeff : ℕ → ℤ) (i : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 width, (coeff k : ℚ) * digitAt width i k

def printedS (q n m tp : ℕ) (pi1 pi2 : ℕ → ℕ)
    (p w : ℕ → ℤ) (g i : ℕ) : ℚ :=
  let h : ℚ := (q : ℚ) / 2
  let x := digitAt m i (pi1 1)
  h * chainValue n n pi2 g +
    (∑ l ∈ Finset.Icc 1 n,
      ((1 - 2 * x) * (w l : ℚ)) * digitAt n g l) +
    h * digitAt n g (pi2 n) * x +
    h * chainValue m tp pi1 i +
    (h * n - 2 * (w 0 : ℚ) -
      ∑ l ∈ Finset.Icc 1 n, (w l : ℚ)) * x +
    (∑ k ∈ Finset.Icc 1 m, (h * (p k : ℚ)) * digitAt m i k) +
    h * (p 0 : ℚ)

def claim_1 : Prop :=
  ∀ (q n m v tp : ℕ),
    0 < q → 0 < n → v < tp → tp < m →
  ∀ (delta : ℕ → Fin 2) (pi1 pi2 : ℕ → ℕ) (p w : ℕ → ℤ),
    Set.BijOn pi1 (Set.Icc 1 m) (Set.Icc 1 m) →
    Set.BijOn pi2 (Set.Icc 1 n) (Set.Icc 1 n) →
    (∀ k : ℕ, k < m → 0 ≤ p k ∧ p k < 2) →
    (∀ l : ℕ, l < n → 0 ≤ w l ∧ w l < (q : ℤ)) →
  ∀ (a b : ℕ → Fin 2) (c d : ℕ → Fin q)
    (s t : ℕ → ℕ → Fin q),
    let L := 2 ^ (m - 1) +
      (∑ alpha ∈ Finset.Icc (tp + 1) (m - 1),
        (delta alpha).val * 2 ^ (alpha - 1)) + 2 ^ v
    let Z := 2 ^ (tp - 1) + 2 ^ v
    sequencePair 2 L Z a b →
    sequencePair q (2 ^ n) (2 ^ n) c d →
    (∀ i : ℕ, i < L →
      residueEq 2 ((a i).val : ℚ)
        (chainValue m tp pi1 i + linearValue m p i + (p 0 : ℚ)) ∧
      residueEq 2 ((b i).val : ℚ)
        ((a i).val + digitAt m i (pi1 1))) →
    (∀ g : ℕ, g < 2 ^ n →
      residueEq q ((c g).val : ℚ)
        ((q : ℚ) / 2 * chainValue n n pi2 g +
          linearValue n w g + (w 0 : ℚ)) ∧
      residueEq q ((d g).val : ℚ)
        ((c g).val + (q : ℚ) / 2 * digitAt n g (pi2 1))) →
    (∀ g : ℕ, g < 2 ^ n → ∀ i : ℕ, i < L →
      residueEq q ((s g i).val : ℚ) (printedS q n m tp pi1 pi2 p w g i) ∧
      residueEq q ((t g i).val : ℚ)
        ((s i g).val + (q : ℚ) / 2 * digitAt n g (pi2 1))) →
    arrayPair q (2 ^ n) L (2 ^ n) Z s t

end Audit.A4067s7
