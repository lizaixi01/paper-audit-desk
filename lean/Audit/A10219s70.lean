import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s70

def matrixEntryFromFactors (n1 n2 r : ℕ)
    (u : Fin n1 → Fin r → ℝ) (v : Fin n2 → Fin r → ℝ)
    (a : Fin n1) (b : Fin n2) : ℝ :=
  ∑ k : Fin r, u a k * v b k

def orthonormalColumns (n r : ℕ) (x : Fin n → Fin r → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, x i k * x i l) =
      (if k = l then (1 : ℝ) else (0 : ℝ))

def coherenceBound (n r : ℕ) (x : Fin n → Fin r → ℝ) (μ0 : ℝ) : Prop :=
  ∀ i : Fin n,
    ((n : ℝ) / (r : ℝ)) * (∑ k : Fin r, |x i k| ^ 2) ≤ μ0

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ) (μ0 : ℝ)
    (u : Fin n1 → Fin r → ℝ) (v : Fin n2 → Fin r → ℝ),
    0 < n1 → 0 < n2 → 0 < r → 0 < μ0 →
    orthonormalColumns n1 r u →
    orthonormalColumns n2 r v →
    coherenceBound n1 r u μ0 →
    coherenceBound n2 r v μ0 →
    (∀ a : Fin n1,
      (∑ b : Fin n2,
        |matrixEntryFromFactors n1 n2 r u v a b| ^ 2) ≤
        μ0 * (r : ℝ) / ((min n1 n2 : ℕ) : ℝ)) ∧
    (∀ b : Fin n2,
      (∑ a : Fin n1,
        |matrixEntryFromFactors n1 n2 r u v a b| ^ 2) ≤
        μ0 * (r : ℝ) / ((min n1 n2 : ℕ) : ℝ))

end Audit.A10219s70
