import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775s6

open Complex

noncomputable def xi (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

def corr (A B : ℤ → ℂ) (L : ℕ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ Finset.Icc 0 ((L : ℤ) - 1 - u), A (i + u) * star (B i)
  else if -(L : ℤ) < u ∧ u < 0 then
    ∑ i ∈ Finset.Icc 0 ((L : ℤ) - 1 + u), A i * star (B (i - u))
  else
    0

def isZCP (A B : ℤ → ℂ) (L Z : ℕ) : Prop :=
  Z ≤ L ∧
  (∀ u : ℤ, -(Z:ℤ) < u → u < (Z:ℤ) → u ≠ 0 → corr A A L u + corr B B L u = 0) ∧
  corr A A L 0 + corr B B L 0 = (2 * L : ℂ)

def corr2 (C D : ℤ → ℤ → ℂ) (L1 L2 : ℕ) (u1 u2 : ℤ) : ℂ :=
  if 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
    ∑ i ∈ Finset.Icc 0 ((L1 : ℤ) - 1 - u1), ∑ g ∈ Finset.Icc 0 ((L2 : ℤ) - 1 - u2),
      D (i + u1) (g + u2) * star (D i g)
  else if 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ -(L2 : ℤ) < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.Icc 0 ((L1 : ℤ) - 1 - u1), ∑ g ∈ Finset.Icc 0 ((L2 : ℤ) - 1 + u2),
      D (i + u1) g * star (D i (g - u2))
  else if -(L1 : ℤ) < u1 ∧ u1 < 0 ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
    ∑ i ∈ Finset.Icc 0 ((L1 : ℤ) - 1 + u1), ∑ g ∈ Finset.Icc 0 ((L2 : ℤ) - 1 - u2),
      D i (g + u2) * star (D (i - u1) g)
  else if -(L1 : ℤ) < u1 ∧ u1 < 0 ∧ -(L2 : ℤ) < u2 ∧ u2 < 0 then
    ∑ i ∈ Finset.Icc 0 ((L1 : ℤ) - 1 + u1), ∑ g ∈ Finset.Icc 0 ((L2 : ℤ) - 1 + u2),
      D i g * star (D (i - u1) (g - u2))
  else
    0

def isZCAP (C D : ℤ → ℤ → ℂ) (L1 L2 Z1 Z2 : ℕ) : Prop :=
  corr2 C C L1 L2 0 0 + corr2 D D L1 L2 0 0 = (2 * (L1 * L2) : ℂ) ∧
  ∀ u1 u2 : ℤ,
    0 ≤ |u1| ∧ |u1| < (Z1 : ℤ) ∧ 0 ≤ |u2| ∧ |u2| < (Z2 : ℤ) ∧ (u1, u2) ≠ (0, 0) →
      corr2 C C L1 L2 u1 u2 + corr2 D D L1 L2 u1 u2 = 0

def isGCAP (C D : ℤ → ℤ → ℂ) (L1 L2 : ℕ) : Prop := isZCAP C D L1 L2 L1 L2

def claim_1 : Prop :=
  ∀ (q : ℕ), 0 < q →
    ∀ (L1 L2 Z1 Z2 : ℕ) (a b c d : ℤ → ℤ),
      (∀ i : ℤ, 0 ≤ i → i < (L1 : ℤ) → (a i = 0 ∨ a i = 1) ∧ (b i = 0 ∨ b i = 1)) →
      (∀ g : ℤ, 0 ≤ g → g < (L2 : ℤ) → 0 ≤ c g ∧ c g < (q : ℤ) ∧ 0 ≤ d g ∧ d g < (q : ℤ)) →
      isZCP (fun i => xi 2 ^ (a i)) (fun i => xi 2 ^ (b i)) L1 Z1 →
      isZCP (fun g => xi q ^ (c g)) (fun g => xi q ^ (d g)) L2 Z2 →
      let drev : ℤ → ℤ := fun g => d ((L2 : ℤ) - 1 - g)
      let s : ℤ → ℤ → ℤ := fun i g =>
        c g - (drev g + c g) * ((a i + b i) % 2) + ((q / 2 : ℕ) : ℤ) * (a i)
      let t : ℤ → ℤ → ℤ := fun i g =>
        d g - (drev g + c g) * ((a i + b i) % 2) + ((q / 2 : ℕ) : ℤ) * (a i)
      let S : ℤ → ℤ → ℂ := fun i g => xi q ^ (s i g)
      let T : ℤ → ℤ → ℂ := fun i g => xi q ^ (t i g)
      isZCAP S T L1 L2 Z1 Z2 ∧
      (L1 = Z1 ∧ L2 = Z2 → isGCAP S T L1 L2)

end Audit.A3775s6
