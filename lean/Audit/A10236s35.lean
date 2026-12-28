import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s35

open scoped BigOperators

def IsIntegerPart (d : ℕ) (x : ℝ) : Prop :=
  (d : ℝ) ≤ x ∧ x < (d : ℝ) + 1

def ColumnStandardized {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ j : Fin p,
    (∑ i : Fin n, X i j = 0) ∧
    (∑ i : Fin n, (X i j) ^ 2 = (n : ℝ) - 1)

noncomputable def componentwiseCoeff {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (i : Fin p) : ℝ :=
  ∑ r : Fin n, X r i * y r

noncomputable def infiniteRidgeCoeff {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  fun i : Fin p => componentwiseCoeff X y i

noncomputable def infiniteRidgeCoeffOn {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (S : Finset (Fin p)) : Fin p → ℝ :=
  fun i : Fin p => if i ∈ S then infiniteRidgeCoeff X y i else 0

def IsTopSubset {p : ℕ} (score : Fin p → ℝ)
    (S T : Finset (Fin p)) (d : ℕ) : Prop :=
  T ⊆ S ∧ T.card = d ∧ d ≤ S.card ∧
    ∀ i ∈ T, ∀ j ∈ S, j ∉ T → |score i| ≥ |score j|

def IsInfiniteITRRSRun {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (delta : ℝ) (k : ℕ) (M : ℕ → Finset (Fin p)) : Prop :=
  M 0 = Finset.univ ∧
  ∀ t : ℕ, t < k →
    ∃ d : ℕ, IsIntegerPart d (delta ^ (t + 1) * (p : ℝ)) ∧
      IsTopSubset (infiniteRidgeCoeffOn X y (M t)) (M t) (M (t + 1)) d

def IsInfiniteITRRSFinal {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (delta : ℝ) (k : ℕ) (Mseq : ℕ → Finset (Fin p))
    (M : Finset (Fin p)) : Prop :=
  0 < delta ∧ delta < 1 ∧ 0 < k ∧
  IsInfiniteITRRSRun X y delta k Mseq ∧ Mseq k = M ∧
  ∃ (d dprev : ℕ),
    IsIntegerPart d (delta ^ k * (p : ℝ)) ∧ M.card = d ∧ d < n ∧
    IsIntegerPart dprev (delta ^ (k - 1) * (p : ℝ)) ∧
    (Mseq (k - 1)).card = dprev ∧ n ≤ dprev

def IsSISModel {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (gamma : ℝ) (M : Finset (Fin p)) : Prop :=
  0 < gamma ∧ gamma < 1 ∧
  ∃ d : ℕ, IsIntegerPart d (gamma * (n : ℝ)) ∧
    IsTopSubset (infiniteRidgeCoeff X y) Finset.univ M d

def claim_1 : Prop :=
  ∀ (n p : ℕ), 2 ≤ n → n < p →
  ∀ (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
    ColumnStandardized X →
    (∀ (delta : ℝ) (k : ℕ) (Mseq : ℕ → Finset (Fin p)),
      0 < delta → delta < 1 → 0 < k →
      IsInfiniteITRRSRun X y delta k Mseq →
      ∀ (t : ℕ), t ≤ k → ∀ (i j : Fin p),
        i ∈ Mseq t → j ∈ Mseq t →
        ((|infiniteRidgeCoeffOn X y (Mseq t) i| ≥
            |infiniteRidgeCoeffOn X y (Mseq t) j|) ↔
          (|infiniteRidgeCoeff X y i| ≥
            |infiniteRidgeCoeff X y j|))) ∧
    (∀ (gamma : ℝ) (M : Finset (Fin p)),
      IsSISModel X y gamma M →
      ∃ (delta : ℝ) (k : ℕ) (Mseq : ℕ → Finset (Fin p)),
        IsInfiniteITRRSFinal X y delta k Mseq M)

end Audit.A10236s35
