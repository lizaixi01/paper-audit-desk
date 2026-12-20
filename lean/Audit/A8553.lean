import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8553

noncomputable def smkExp (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale c (PowerSeries.exp ℂ)

noncomputable def smkY1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.C ((k.factorial : ℂ)⁻¹) * (PowerSeries.C lam * smkExp 1 + 1) ^ k)

noncomputable def smkY2 (n k : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) *
      (PowerSeries.C lam * smkExp 1 + PowerSeries.C lam⁻¹ * smkExp (-1) + 2) ^ k)

noncomputable def smkWbase (lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.C lam * smkExp 1 + PowerSeries.C lam⁻¹ * smkExp (-1) + 2

noncomputable def smkW (n : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n ((smkWbase lam)⁻¹)

noncomputable def smkWk (n k : ℕ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n (((smkWbase lam)⁻¹) ^ k)

noncomputable def smkWkx (n k : ℕ) (x : ℝ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n (((smkWbase lam)⁻¹) ^ k * smkExp (x : ℂ))

noncomputable def smkE1 (n k : ℕ) (x : ℝ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    ((PowerSeries.C (2 : ℂ) * (PowerSeries.C lam * smkExp 1 + 1)⁻¹) ^ k * smkExp (x : ℂ))

noncomputable def smkEs (n k : ℕ) (x : ℝ) (lam : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    ((PowerSeries.C (2 : ℂ) * (PowerSeries.C lam * smkExp 1 + PowerSeries.C lam⁻¹ * smkExp (-1))⁻¹) ^ k * smkExp (x : ℂ))

noncomputable def smkY3 (n k : ℕ) (lam : ℂ) (a b : ℝ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.C ((k.factorial : ℂ)⁻¹) *
      (smkExp ((b * (k : ℝ) : ℝ) : ℂ) * (PowerSeries.C lam * smkExp ((a - b : ℝ) : ℂ) + 1) ^ k))

def claim_9 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    ∫ x in (0 : ℝ)..(1 : ℝ), smkY3 n k lam 1 x =
        ((n : ℂ) + 1)⁻¹ * ∑ m ∈ Finset.range (n + 1), (k : ℂ) ^ m * smkY1 (n - m) k lam ∧
    ∫ x in (0 : ℝ)..(1 : ℝ), smkY3 n k lam 1 x =
        (((n : ℂ) + 1) * (k.factorial : ℂ))⁻¹ *
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * lam ^ j *
            ∑ m ∈ Finset.range (n + 1), (k : ℂ) ^ m * (j : ℂ) ^ (n - m)

def claim_15 : Prop :=
  ∀ (n : ℕ) (lam : ℂ), lam ≠ 0 → lam ≠ -1 → lam ^ 2 + 1 ≠ 0 →
    smkW n lam = lam / 4 * ∑ m ∈ Finset.range (n + 1),
      (Nat.choose n m : ℂ) * smkEs m 1 1 lam * smkEs (n - m) 1 1 lam

def claim_16 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (k : ℕ) (lam : ℂ), lam ≠ 0 → lam ≠ -1 →
    ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) * smkWk (n - m) k lam * smkY2 m k lam = 0

def claim_17 : Prop :=
  ∀ (n k : ℕ) (x : ℝ) (lam : ℂ), lam ≠ 0 → lam ≠ -1 →
    smkWkx n k x lam = ∑ m ∈ Finset.range (n + 1),
      (Nat.choose n m : ℂ) * (x : ℂ) ^ (n - m) * smkWk m k lam

def claim_18 : Prop :=
  ∀ (n k : ℕ) (x : ℝ) (lam : ℂ), lam ≠ 0 → lam ≠ -1 →
    smkWkx n k x lam = ((4 : ℂ) ^ k)⁻¹ * ∑ m ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (n - m) * (Nat.choose n m : ℂ) * smkE1 m k (x / 2) lam *
        smkE1 (n - m) k (x / 2) lam⁻¹

end Audit.A8553
