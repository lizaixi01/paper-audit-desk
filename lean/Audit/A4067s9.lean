import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s9

noncomputable def digitValue (width index place : ℕ) : ℝ :=
  ((index / 2 ^ (width - place) % 2 : ℕ) : ℝ)

noncomputable def firstBinaryPolynomial (i : ℕ) : ℝ :=
  let x := digitValue 4 i
  x 1 + x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 4 + x 1 * x 2 * x 4

noncomputable def secondBinaryPolynomial (i : ℕ) : ℝ :=
  let x := digitValue 4 i
  x 2 + x 4 + x 1 * x 3 + x 2 * x 3 + x 3 * x 4 + x 1 * x 4 +
    x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4

noncomputable def printedMultiplier (i : ℕ) : ℝ :=
  let x := digitValue 4 i
  x 1 + x 4 + x 1 * x 2 + x 2 * x 3 + x 2 * x 4 + x 3 * x 4 +
    x 1 * x 4 + x 1 * x 2 * x 3 + x 1 * x 3 * x 4

noncomputable def phaseValue (q : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (q : ℂ))

noncomputable def overlapCorrelation (r c : ℕ) (a : ℕ → ℕ → ℂ)
    (u v : ℤ) : ℂ :=
  ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range c,
    if 0 ≤ (i : ℤ) + u ∧ (i : ℤ) + u < (r : ℤ) ∧
       0 ≤ (j : ℤ) + v ∧ (j : ℤ) + v < (c : ℤ) then
      a ((i : ℤ) + u).toNat ((j : ℤ) + v).toNat * star (a i j)
    else 0

def rectangularComplementarity (r c zr zc : ℕ) (a b : ℕ → ℕ → ℂ) : Prop :=
  zr ≤ r ∧ zc ≤ c ∧
  overlapCorrelation r c a 0 0 + overlapCorrelation r c b 0 0 =
    (2 : ℂ) * (r : ℂ) * (c : ℂ) ∧
  ∀ u v : ℤ, |u| < (zr : ℤ) → |v| < (zc : ℤ) →
    (u ≠ 0 ∨ v ≠ 0) →
    overlapCorrelation r c a u v + overlapCorrelation r c b u v = 0

def sequenceComplementarity (len zone : ℕ) (a b : ℕ → ℂ) : Prop :=
  rectangularComplementarity 1 len 1 zone (fun _ j => a j) (fun _ j => b j)

def hasAlphabet (q len : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ j < len, ∃ k : Fin q, a j = phaseValue q (k.val : ℝ)

noncomputable def gdjFirst (q m : ℕ) (p : ℕ → ℕ) (v : ℕ → Fin q)
    (g : ℕ) : ℝ :=
  (q : ℝ) / 2 * (∑ l ∈ Finset.Icc 1 (m - 1),
    digitValue m g (p l) * digitValue m g (p (l + 1))) +
    (∑ l ∈ Finset.Icc 1 m, (v l).val * digitValue m g l) + (v 0).val

noncomputable def gdjSecond (q m : ℕ) (p : ℕ → ℕ) (v : ℕ → Fin q)
    (g : ℕ) : ℝ :=
  gdjFirst q m p v g + (q : ℝ) / 2 * digitValue m g (p 1)

noncomputable def printedFirstArray (q m : ℕ) (p : ℕ → ℕ) (v : ℕ → Fin q)
    (i g : ℕ) : ℝ :=
  gdjFirst q m p v g + (q : ℝ) / 2 * firstBinaryPolynomial i +
    ((q : ℝ) / 2 * digitValue m g (p m) + (q : ℝ) / 2 * (m : ℝ) -
      2 * (∑ l ∈ Finset.Icc 1 m, (v l).val * digitValue m g l) -
      (∑ l ∈ Finset.Icc 1 m, ((v l).val : ℝ)) - 2 * (v 0).val) *
      printedMultiplier i

noncomputable def printedSecondArray (q m : ℕ) (p : ℕ → ℕ) (v : ℕ → Fin q)
    (i g : ℕ) : ℝ :=
  printedFirstArray q m p v i g + (q : ℝ) / 2 * digitValue m g (p 1)

def claim_1 : Prop :=
  ∀ q m : ℕ, 0 < q → 0 < m →
  ∀ p : ℕ → ℕ, Set.BijOn p (Set.Icc 1 m) (Set.Icc 1 m) →
  ∀ v : ℕ → Fin q,
    let a := fun i => phaseValue 2 (firstBinaryPolynomial i)
    let b := fun i => phaseValue 2 (secondBinaryPolynomial i)
    let c := fun g => phaseValue q (gdjFirst q m p v g)
    let d := fun g => phaseValue q (gdjSecond q m p v g)
    let s := fun i g => phaseValue q (printedFirstArray q m p v i g)
    let t := fun i g => phaseValue q (printedSecondArray q m p v i g)
    sequenceComplementarity 14 12 a b →
    hasAlphabet q (2 ^ m) c → hasAlphabet q (2 ^ m) d →
    sequenceComplementarity (2 ^ m) (2 ^ m) c d →
    (∀ i < 14, hasAlphabet q (2 ^ m) (s i) ∧ hasAlphabet q (2 ^ m) (t i)) ∧
    rectangularComplementarity 14 (2 ^ m) 12 (2 ^ m) s t

end Audit.A4067s9
