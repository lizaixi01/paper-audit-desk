import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s27

def covariateMatrix {n m : ℕ} (X : Fin n → Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun j i => X i j

def prediction {n m : ℕ} (X : Fin n → Fin m → ℝ)
    (b : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, X i j * b j

noncomputable def coefficientSupport {m : ℕ} (b : Fin m → ℝ) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j => b j ≠ 0) (Classical.decPred _) Finset.univ

def OneCovariateStep {n m : ℕ} (X : Fin n → Fin m → ℝ)
    (μ μ' : Fin n → ℝ) : Prop :=
  ∃ (j : Fin m) (γ : ℝ), ∀ i, μ' i = μ i + γ * X i j

def LARSPath {n m : ℕ} (X : Fin n → Fin m → ℝ)
    (μ : ℕ → Fin n → ℝ) (b : ℕ → Fin m → ℝ) : Prop :=
  μ 0 = 0 ∧
  b 0 = 0 ∧
  (∀ k, μ k = prediction X (b k)) ∧
  (∀ k, μ (k + 1) = μ k ∨ OneCovariateStep X (μ k) (μ (k + 1))) ∧
  (∀ k j, b (k + 1) j = b k j ∨ b k j = 0)

def claim_1 : Prop :=
  ∀ (n m k : ℕ) (X : Fin n → Fin m → ℝ)
    (μ : ℕ → Fin n → ℝ) (b : ℕ → Fin m → ℝ),
    k ≤ m →
    (∀ i, ∑ j, X i j = 0) →
    (∀ j, ∑ i, X i j = 0) →
    (∀ j, ∑ i, (X i j) ^ 2 = 1) →
    LinearIndependent ℝ (fun j => fun i => X i j) →
    LARSPath X μ b →
    (coefficientSupport (b k)).card = k

end Audit.A3358s27
