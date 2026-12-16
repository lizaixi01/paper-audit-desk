import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s84

def SymmetricTensor (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) : Prop :=
  ∀ i j k, S i j k = S i k j ∧ S i j k = S j i k ∧ S i j k = S j k i ∧
    S i j k = S k i j ∧ S i j k = S k j i

def L2Eigenvalue (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) (d a b : ℚ)
    (x : Fin n → ℝ) : Prop :=
  ∀ k, (∑ i, ∑ j, ((S i j k : ℝ) * x i * x j)) =
    ((a : ℝ) + (b : ℝ) * Real.sqrt (d : ℝ)) * x k

def L3Eigenvalue (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) (d a b : ℚ)
    (x : Fin n → ℝ) : Prop :=
  ∀ k, (∑ i, ∑ j, ((S i j k : ℝ) * x i * x j)) =
    ((a : ℝ) + (b : ℝ) * Real.sqrt (d : ℝ)) * (x k) ^ 2

def IsSymmetricEigenvalue (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) (d a b : ℚ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧
    (L2Eigenvalue n S d a b x ∨ L3Eigenvalue n S d a b x)

def encodeInput (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) (d a b : ℚ) : ℕ :=
  Nat.pair n (Nat.pair (Encodable.encode S)
    (Nat.pair (Encodable.encode d)
      (Nat.pair (Encodable.encode a) (Encodable.encode b))))

def claim_1 : Prop :=
  ∃ decide : ℕ → Bool,
    Computable decide ∧
    ∀ (n : ℕ) (S : Fin n → Fin n → Fin n → ℚ) (d a b : ℚ),
      0 < n → SymmetricTensor n S →
      (decide (encodeInput n S d a b) = true ↔ IsSymmetricEigenvalue n S d a b)

end Audit.A3816s84
