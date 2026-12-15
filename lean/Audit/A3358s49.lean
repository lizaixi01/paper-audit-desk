import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s49

noncomputable def positiveObjective {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (β : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - ∑ j, X i j * β j) ^ 2

def positiveConstraint {m : ℕ} (β : Fin m → ℝ) (t : ℝ) : Prop :=
  (∑ j, |β j|) ≤ t ∧ ∀ j, 0 ≤ β j

def positiveSolves {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (t : ℝ) (β : Fin m → ℝ) : Prop :=
  positiveConstraint β t ∧
    ∀ β', positiveConstraint β' t →
      positiveObjective X y β ≤ positiveObjective X y β'

noncomputable def positiveCorrelation {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i, X i j * (y i - μ i)

noncomputable def positiveMaxCorrelation {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) : ℝ :=
  sSup {r | ∃ j, r = positiveCorrelation X y μ j}

noncomputable def positiveGramEntry {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (j k : Fin m) : ℝ :=
  ∑ i, X i j * X i k

noncomputable def positiveGram {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j k => positiveGramEntry X j k

noncomputable def positiveInverseGramEntry {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (j k : Fin m) : ℝ :=
  (positiveGram X)⁻¹ j k

noncomputable def positiveScale {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) : ℝ :=
  (∑ j : Fin m, if j ∈ A then
      ∑ k : Fin m, positiveInverseGramEntry X j k else 0) ^ (-(1 : ℝ) / 2)

noncomputable def positiveDirection {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (i : Fin n) : ℝ :=
  ∑ j : Fin m, if j ∈ A then
    positiveScale X A *
      (∑ k : Fin m, positiveInverseGramEntry X j k) * X i j
  else 0

noncomputable def positiveInnerProduct {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (j : Fin m) : ℝ :=
  ∑ i, X i j * positiveDirection X A i

noncomputable def positiveStepCandidates {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ)
    (A : Finset (Fin m)) : Set ℝ :=
  {r | ∃ j, j ∉ A ∧
    r = (positiveMaxCorrelation X y μ - positiveCorrelation X y μ j) /
      (positiveScale X A - positiveInnerProduct X A j) ∧ 0 < r}

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (t : ℝ),
    positiveSolves X y t (fun _ => 0) →
    ∀ (A : Finset (Fin m)) (μ : Fin n → ℝ) (γ : ℝ),
      A = Finset.univ.filter
        (fun j => positiveCorrelation X y μ j = positiveMaxCorrelation X y μ) →
      (∀ j, positiveCorrelation X y μ j ≤ positiveMaxCorrelation X y μ) →
      ((positiveStepCandidates X y μ A).Nonempty ∧
        γ ∈ positiveStepCandidates X y μ A ∧
        ∀ r ∈ positiveStepCandidates X y μ A, γ ≤ r) ∨
      ¬ (positiveStepCandidates X y μ A).Nonempty

end Audit.A3358s49
