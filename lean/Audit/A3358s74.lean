import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s74

open Finset Matrix

noncomputable def corrVec {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (betaHat : Fin m → ℝ) : Fin m → ℝ :=
  fun j => ∑ i, X i j * (y i - ∑ k, X i k * betaHat k)

noncomputable def sOf {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (beta : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - ∑ k, X i k * beta k) ^ 2

noncomputable def tOf {m : ℕ} (beta : Fin m → ℝ) : ℝ :=
  ∑ j, |beta j|

noncomputable def signedMat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (sgn : Fin m → ℝ) (A : Finset (Fin m)) : Matrix (Fin n) (↥A) ℝ :=
  fun i j => sgn j * X i j

noncomputable def gramMat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (sgn : Fin m → ℝ) (A : Finset (Fin m)) : Matrix (↥A) (↥A) ℝ :=
  (signedMat X sgn A)ᵀ * signedMat X sgn A

noncomputable def aval {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (sgn : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  ((fun _ => (1 : ℝ)) ⬝ᵥ ((gramMat X sgn A)⁻¹ *ᵥ (fun _ => (1 : ℝ)))) ^ (-1 / 2 : ℝ)

noncomputable def wvec {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (sgn : Fin m → ℝ) (A : Finset (Fin m)) : ↥A → ℝ :=
  aval X sgn A • ((gramMat X sgn A)⁻¹ *ᵥ (fun _ => (1 : ℝ)))

noncomputable def equiD {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (sgn : Fin m → ℝ) (A : Finset (Fin m)) : Fin m → ℝ :=
  fun j => if hj : j ∈ A then sgn j * wvec X sgn A ⟨j, hj⟩ else 0

noncomputable def sfunc {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (betaHat dvec : Fin m → ℝ) (γ : ℝ) : ℝ :=
  ∑ i, (y i - ∑ k, X i k * (betaHat k + γ * dvec k)) ^ 2

noncomputable def tfunc {m : ℕ} (betaHat dvec : Fin m → ℝ) (γ : ℝ) : ℝ :=
  ∑ j, |betaHat j + γ * dvec j|

noncomputable def dplus {m : ℕ} (A10 : Finset (Fin m)) (dvec : Fin m → ℝ) : ℝ :=
  ∑ j ∈ A10, dvec j

noncomputable def lval {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (A10 : Finset (Fin m)) (dvec : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i, ((∑ k, X i k * dvec k) / dplus A10 dvec) ^ 2)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (betaHat : Fin m → ℝ) (Chat t0 : ℝ) (sgn : Fin m → ℝ)
    (A1 A0 A10 A2 Aact : Finset (Fin m)) (dvec : Fin m → ℝ) (γ : ℝ),
    0 < n →
    0 < m →
    (∑ i, y i) = 0 →
    (∀ j, ∑ i, X i j = 0) →
    (∀ j, ∑ i, (X i j) ^ 2 = 1) →
    LinearIndependent ℝ (fun j => fun i => X i j) →
    tOf betaHat ≤ t0 →
    (∀ beta : Fin m → ℝ, tOf beta ≤ t0 → sOf X y betaHat ≤ sOf X y beta) →
    ((∀ j, |corrVec X y betaHat j| ≤ Chat) ∧ ∃ j, |corrVec X y betaHat j| = Chat) →
    (∀ j, sgn j = Real.sign (corrVec X y betaHat j)) →
    A1 = univ.filter (fun j => betaHat j ≠ 0) →
    A0 = univ.filter (fun j => betaHat j = 0 ∧ |corrVec X y betaHat j| = Chat) →
    A10 = A1 ∪ A0 →
    A2 = A10ᶜ →
    Aact.Nonempty →
    A1 ⊆ Aact →
    Aact ⊆ A10 →
    (∀ j ∈ A1, Real.sign (betaHat j) = sgn j ∧ corrVec X y betaHat j = Chat * sgn j) →
    (((∀ j ∈ A2, dvec j = 0) → dplus A10 dvec ≠ 0 →
      (∀ j ∈ A10, 0 ≤ sgn j * dvec j ∧ 0 ≤ sgn j * (betaHat j + γ * dvec j)) →
      sfunc X y betaHat dvec γ - sfunc X y betaHat dvec 0 =
        -2 * Chat * (tfunc betaHat dvec γ - tfunc betaHat dvec 0)
          + (lval X A10 dvec) ^ 2 * (tfunc betaHat dvec γ - tfunc betaHat dvec 0) ^ 2 ∧
      lval X A10 dvec ≥ aval X sgn Aact ∧
      sfunc X y betaHat dvec γ - sfunc X y betaHat dvec 0 ≥
        -2 * Chat * (tfunc betaHat dvec γ - tfunc betaHat dvec 0)
          + (aval X sgn Aact) ^ 2 * (tfunc betaHat dvec γ - tfunc betaHat dvec 0) ^ 2 ∧
      (dvec = equiD X sgn Aact →
        sfunc X y betaHat dvec γ - sfunc X y betaHat dvec 0 =
          -2 * Chat * (tfunc betaHat dvec γ - tfunc betaHat dvec 0)
            + (aval X sgn Aact) ^ 2 * (tfunc betaHat dvec γ - tfunc betaHat dvec 0) ^ 2)) ∧
    ((¬ ∀ j ∈ A2, dvec j = 0) →
      deriv (fun γ => sfunc X y betaHat dvec γ) 0 > -2 * Chat) ∧
    ((∀ j ∈ A2, dvec j = 0) →
      deriv (fun γ => sfunc X y betaHat dvec γ) 0 = -2 * Chat ∧
      ((¬ ∃ c : ℝ, c ≠ 0 ∧ ∀ j (hj : j ∈ Aact),
          dvec j = c * (sgn j * wvec X sgn Aact ⟨j, hj⟩)) →
        deriv (deriv (fun γ => sfunc X y betaHat dvec γ)) 0 > 2 * aval X sgn Aact)))

end Audit.A3358s74
