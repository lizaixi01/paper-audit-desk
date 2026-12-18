import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7296

noncomputable def smkExp (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale c (PowerSeries.exp ℂ)

noncomputable def smkY1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.C ((k.factorial : ℂ)⁻¹) * (PowerSeries.C lam * smkExp 1 + 1) ^ k)

noncomputable def smkS2 (n k : ℕ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.C ((k.factorial : ℂ)⁻¹) * (smkExp 1 - 1) ^ k)

noncomputable def smkY2 (n k : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) *
      (PowerSeries.C lam * smkExp 1 + PowerSeries.C lam⁻¹ * smkExp (-1) + 2) ^ k)

noncomputable def smkY3 (n k : ℕ) (lam : ℂ) (a b : ℝ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.C ((k.factorial : ℂ)⁻¹) *
      (smkExp ((b * (k : ℝ) : ℝ) : ℂ) * (PowerSeries.C lam * smkExp ((a - b : ℝ) : ℂ) + 1) ^ k))

noncomputable def smkArr (n k : ℕ) (x : ℝ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.C ((k.factorial : ℂ)⁻¹) *
      (smkExp (x : ℂ) * (PowerSeries.C lam * smkExp 1 - 1) ^ k))

noncomputable def smkCent (n k : ℕ) : ℂ :=
  ((2 * n).factorial : ℂ) * PowerSeries.coeff (2 * n)
    (PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) * (smkExp 1 + smkExp (-1) - 2) ^ k)

noncomputable def smkWbase (lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.C lam * smkExp 1 + PowerSeries.C lam⁻¹ * smkExp (-1) + 2

noncomputable def smkW (n : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n ((smkWbase lam)⁻¹)

noncomputable def smkWk (n k : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n (((smkWbase lam)⁻¹) ^ k)

noncomputable def smkWneg (n k : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n ((smkWbase lam) ^ k)

noncomputable def smkWkx (n k : ℕ) (x : ℝ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n (((smkWbase lam)⁻¹) ^ k * smkExp (x : ℂ))

noncomputable def smkE1 (n k : ℕ) (x : ℝ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    ((PowerSeries.C (2 : ℂ) * (PowerSeries.C lam * smkExp 1 + 1)⁻¹) ^ k * smkExp (x : ℂ))

noncomputable def smkEs (n k : ℕ) (x : ℝ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    ((PowerSeries.C (2 : ℂ) * (PowerSeries.C lam * smkExp 1 + PowerSeries.C lam⁻¹ * smkExp (-1))⁻¹) ^ k * smkExp (x : ℂ))

noncomputable def smkEneg (n k : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    ((PowerSeries.C (2 : ℂ))⁻¹ * (PowerSeries.C lam * smkExp 1 + 1)) ^ k

noncomputable def smkEsnegx (n k : ℕ) (x : ℝ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (((PowerSeries.C (2 : ℂ))⁻¹ * (PowerSeries.C lam * smkExp 1 + PowerSeries.C lam⁻¹ * smkExp (-1))) ^ k * smkExp (x : ℂ))

noncomputable def smkEsneg (n k : ℕ) (lam : ℂ) : ℂ :=
  smkEsnegx n k 0 lam


def claim_1 : Prop :=
  ∀ (n k : ℕ), 0 < n → ∀ lam : ℂ,
    smkY1 n k lam = (k.factorial : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j

def claim_2 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    smkY2 n k lam = ((2 * k).factorial : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        (∑ l ∈ Finset.range (j + 1), (Nat.choose j l : ℂ) *
          ((2 * (l : ℤ) - (j : ℤ) : ℤ) : ℂ) ^ n * lam ^ (2 * (l : ℤ) - (j : ℤ)))

def claim_3 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ) (a b : ℝ),
    smkY3 n k lam a b = (k.factorial : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * lam ^ j *
        (((b * (k : ℝ) + (j : ℝ) * (a - b) : ℝ)) : ℂ) ^ n

def claim_4 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ) (a b : ℝ),
    smkY3 n k lam a b = ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n + 1),
      (Nat.choose n m : ℂ) * (a : ℂ) ^ m * (b : ℂ) ^ (n - m) * smkY1 m j lam * smkS2 (n - m) (k - j)

def claim_5 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ) (a b : ℝ),
    smkY3 n k lam a b = ∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℂ) * ((a - b : ℝ) : ℂ) ^ j * ((b * (k : ℝ) : ℝ) : ℂ) ^ (n - j) * smkY1 j k lam

def claim_7 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ) (a b : ℝ), a ≠ b →
    smkY3 n k (-(lam ^ 2)) a b = (-1 : ℂ) ^ k * (k.factorial : ℂ) *
      (((a - b) / 2 : ℝ) : ℂ) ^ n *
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * smkY1 n j lam * smkArr (n - j) k (b / (a - b)) 1

def claim_8 : Prop :=
  (∀ (n k : ℕ), Even n →
    smkY3 n k 1 1 (-1) = (k.factorial : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (-2 : ℂ) ^ (k - j) * ((2 * j).factorial : ℂ) * smkCent n j) ∧
  (∀ (n k : ℕ), Odd n → smkY3 n k 1 1 (-1) = 0)

def claim_9 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    ∫ x in (0 : ℝ)..(1 : ℝ), smkY3 n k lam 1 x =
        ((n : ℂ) + 1)⁻¹ * ∑ m ∈ Finset.range (n + 1), (k : ℂ) ^ m * smkY1 (n - m) k lam ∧
    ∫ x in (0 : ℝ)..(1 : ℝ), smkY3 n k lam 1 x =
        (((n : ℂ) + 1) * (k.factorial : ℂ))⁻¹ *
          ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j *
            ∑ m ∈ Finset.range (n + 1), (k : ℂ) ^ m * (j : ℂ) ^ (-(m : ℤ))

def claim_10 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ) (a b : ℝ), 0 < k →
    smkY3 (n + 1) k lam a b = ((b * (k : ℝ) : ℝ) : ℂ) * smkY3 n k lam a b +
      ((a - b : ℝ) : ℂ) * smkY3 n (k - 1) lam a b

def claim_11 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    smkEneg n k lam = (k.factorial : ℂ) * ((2 : ℂ) ^ k)⁻¹ * smkY1 n k lam

def claim_12 : Prop :=
  ∀ (n k : ℕ) (x : ℝ) (lam : ℂ), k ≠ 0 → lam ≠ 0 →
    smkEsnegx n k x lam = (k.factorial : ℂ) * (2 : ℂ) ^ ((n : ℤ) - (k : ℤ)) / lam ^ k *
      smkY3 n k (lam ^ 2) ((x + (k : ℝ)) / (2 * (k : ℝ))) ((x - (k : ℝ)) / (2 * (k : ℝ)))

def claim_13 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    smkEsneg n k lam = (k.factorial : ℂ) * (2 : ℂ) ^ ((n : ℤ) - (k : ℤ)) / lam ^ k *
      smkY3 n k (lam ^ 2) (1 / 2) (-(1 / 2))

def claim_14 : Prop :=
  ∀ lam : ℂ, lam ≠ 0 → lam ≠ -1 →
    smkW 0 lam = lam / (lam + 1) ^ 2 ∧
      ∀ n : ℕ, 0 < n →
        2 * smkW n lam + lam * (∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) * smkW m lam) +
          lam⁻¹ * (∑ m ∈ Finset.range (n + 1), (-1 : ℂ) ^ (n - m) * (Nat.choose n m : ℂ) * smkW m lam) = 0

def claim_15 : Prop :=
  ∀ (n : ℕ) (lam : ℂ), lam ≠ 0 →
    smkW n lam = lam / 4 * ∑ m ∈ Finset.range (n + 1),
      (Nat.choose n m : ℂ) * smkEs m 1 1 lam * smkEs (n - m) 1 1 lam

def claim_16 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (k : ℕ) (lam : ℂ), lam ≠ 0 →
    ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) * smkWk (n - m) k lam * smkY2 m k lam = 0

def claim_17 : Prop :=
  ∀ (n k : ℕ) (x : ℝ) (lam : ℂ), lam ≠ 0 →
    smkWkx n k x lam = ∑ m ∈ Finset.range (n + 1),
      (Nat.choose n m : ℂ) * (x : ℂ) ^ (n - m) * smkWk m k lam

def claim_18 : Prop :=
  ∀ (n k : ℕ) (x : ℝ) (lam : ℂ), lam ≠ 0 →
    smkWkx n k x lam = ((4 : ℂ) ^ k)⁻¹ * ∑ m ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (n - m) * (Nat.choose n m : ℂ) * smkE1 m k (x / 2) lam * smkE1 (n - m) k (x / 2) lam⁻¹

def claim_19 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 → smkWneg n k lam = ((2 * k).factorial : ℂ) * smkY2 n k lam

def claim_20 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    smkEsneg n k lam = ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℂ) * ((2 : ℂ) ^ m)⁻¹ * smkWneg n m lam

end Audit.A7296
