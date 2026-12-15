import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s84

def SymmetricTensorQ (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) : Prop :=
  ∀ i j k : Fin n,
    S i j k = S i k j ∧
    S i j k = S j i k ∧
    S i j k = S j k i ∧
    S i j k = S k i j ∧
    S i j k = S k j i

def L2Eigenvalue (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k : Fin n,
    (∑ i : Fin n, ∑ j : Fin n, (S i j k : ℝ) * x i * x j) = lam * x k

def L3Eigenvalue (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k : Fin n,
    (∑ i : Fin n, ∑ j : Fin n, (S i j k : ℝ) * x i * x j) = lam * (x k) ^ 2

def InQuadraticIrrationalField (d : ℚ) (lam : ℝ) : Prop :=
  ∃ a b : ℚ, lam = (a : ℝ) + (b : ℝ) * Real.sqrt (d : ℝ)

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (S : Fin n → Fin n → Fin n → ℚ), SymmetricTensorQ n S →
      ∀ (d : ℚ) (lam : ℝ), InQuadraticIrrationalField d lam →
        (∃ x : Fin n → ℝ, x ≠ 0 ∧ L2Eigenvalue n S lam x) ∨
        (∃ x : Fin n → ℝ, x ≠ 0 ∧ L3Eigenvalue n S lam x)

end Audit.A3816s84
