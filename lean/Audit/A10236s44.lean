import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s44

noncomputable def plsObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (pen : Fin d → ℝ → ℝ) (beta : Fin d → ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (y i - dotProduct (X i) beta) ^ 2 +
    ∑ j : Fin d, pen j |beta j|

noncomputable def llaObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (pen : Fin d → ℝ → ℝ) (bhatPrev beta : Fin d → ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (y i - dotProduct (X i) beta) ^ 2 +
    ∑ j : Fin d, |deriv (pen j) (|bhatPrev j|)| * |beta j|

noncomputable def adaLassoObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (omega beta : Fin d → ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (y i - dotProduct (X i) beta) ^ 2 +
    lam * ∑ j : Fin d, omega j * |beta j|

def isRootNConsistent {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, MeasureTheory.Measure (Ω n)) (d : ℕ)
    (betaTrue : Fin d → ℝ) (bhat : ∀ n, Ω n → Fin d → ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in Filter.atTop,
      (P n {ω | Real.sqrt (n : ℝ) *
        Real.sqrt (∑ j : Fin d, (bhat n ω j - betaTrue j) ^ 2) > M}).toReal < eps

def claim_1 : Prop :=
  ∀ (Ω : ℕ → Type) (ms : ∀ n, MeasurableSpace (Ω n))
    (P : ∀ n, MeasureTheory.Measure (Ω n))
    (d : ℕ)
    (X : ∀ n, Ω n → Matrix (Fin n) (Fin d) ℝ)
    (y : ∀ n, Ω n → Fin n → ℝ)
    (betaTrue : Fin d → ℝ)
    (bhat : ∀ n, Ω n → Fin d → ℝ)
    (lam gamma : ℝ),
    (∀ n, MeasureTheory.IsProbabilityMeasure (P n)) →
    0 ≤ lam →
    0 ≤ gamma →
    isRootNConsistent P d betaTrue bhat →
    let pLam : Fin d → ℝ → ℝ := fun _ t => t ^ (1 - gamma)
    ∀ n (ω : Ω n) (beta : Fin d → ℝ),
      let wHat : Fin d → ℝ := fun j => (|bhat n ω j| ^ gamma)⁻¹
      adaLassoObj (X n ω) (y n ω) lam wHat beta =
        llaObj (X n ω) (y n ω) pLam (bhat n ω) beta

end Audit.A10236s44
