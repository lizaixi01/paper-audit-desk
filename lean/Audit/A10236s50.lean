import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s50

noncomputable def sampleMean {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, v i) / (n : ℝ)

noncomputable def sampleCov {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (u i - sampleMean u) * (v i - sampleMean v)) / ((n : ℝ) - 1)

noncomputable def sampleStdDev {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (sampleCov v v)

def isOLSResidual {n p : ℕ} (X : Fin n → Fin p → ℝ) (A : Finset (Fin p))
    (y r : Fin n → ℝ) : Prop :=
  ∃ betaHat : Fin p → ℝ,
    (∀ i : Fin n, r i = y i - (∑ j ∈ A, X i j * betaHat j)) ∧
    (∀ beta : Fin p → ℝ,
      (∑ i : Fin n, (y i - (∑ j ∈ A, X i j * betaHat j)) ^ 2) ≤
      (∑ i : Fin n, (y i - (∑ j ∈ A, X i j * beta j)) ^ 2))

def claim_1 : Prop :=
  ∀ (n p k₁ : ℕ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (A₁ : Finset (Fin p)),
    A₁.card = k₁ →
    (∀ j : Fin p, sampleMean (fun i => X i j) = 0 ∧ sampleStdDev (fun i => X i j) = 1) →
    (∃ r : Fin n → ℝ, isOLSResidual X A₁ y r) ∧
    (∀ r : Fin n → ℝ, isOLSResidual X A₁ y r →
      ∀ j ∈ A₁, sampleCov r (fun i => X i j) = 0)

end Audit.A10236s50
