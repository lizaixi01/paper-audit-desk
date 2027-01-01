import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s34

def Orth {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M * Matrix.transpose M = (1 : Matrix (Fin n) (Fin n) ℝ) ∧
  Matrix.transpose M * M = (1 : Matrix (Fin n) (Fin n) ℝ)

def Diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → M i j = 0

def RectDiag {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin k) (j : Fin n), i.val ≠ j.val → M i j = 0

def Sigma11 {P n : ℕ} (x : Fin P → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (Finset.univ : Finset (Fin P)).sum (fun μ => x μ i * x μ j)

def Sigma31 {P n k : ℕ} (y : Fin P → Fin k → ℝ) (x : Fin P → Fin n → ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  fun i j => (Finset.univ : Finset (Fin P)).sum (fun μ => y μ i * x μ j)

def claim_1 : Prop :=
  ∀ (P n k : ℕ)
    (x : Fin P → Fin n → ℝ)
    (y : Fin P → Fin k → ℝ)
    (Q V : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin k) (Fin k) ℝ)
    (S31 : Matrix (Fin k) (Fin n) ℝ)
    (Λ M R2 W21 D : Matrix (Fin n) (Fin n) ℝ),
      Orth Q →
      Diag Λ →
      (∀ i : Fin n, 0 ≤ Λ i i) →
      Sigma11 x = Q * Λ * Matrix.transpose Q →
      Orth U →
      Orth V →
      RectDiag S31 →
      (∀ (i : Fin k) (j : Fin n), i.val = j.val → 0 ≤ S31 i j) →
      Sigma31 y x = U * S31 * Matrix.transpose V →
      Orth R2 →
      Diag M →
      Diag D →
      (∀ i : Fin n, 0 < D i i) →
      (∀ i : Fin n, D i i * D i i = M i i) →
      W21 = R2 * D * Matrix.transpose Q →
      ((∃ D1 : Matrix (Fin n) (Fin n) ℝ,
          Diag D1 ∧
          (∀ i : Fin n, 0 < D1 i i) ∧
          (∀ i : Fin n, D1 i i * D1 i i = M i i) ∧
          W21 = R2 * D1 * Matrix.transpose V) ↔ Q = V)

end Audit.A10265s34
