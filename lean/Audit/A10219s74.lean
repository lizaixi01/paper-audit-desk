import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s74

def d_r (n r : ℕ) : ℕ := r * (2 * n - r)

def claim_1 : Prop :=
  ∀ (n r m : ℕ), 0 < n → 0 < r → 0 < m →
    (d_r n r : ℝ) / (m : ℝ) > 1 →
    ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.rank = r →
      ∀ (Ω : Finset (Fin n × Fin n)), Ω.card = m →
        Set.Infinite { X : Matrix (Fin n) (Fin n) ℝ |
          X.rank = r ∧ ∀ (i j : Fin n), (i, j) ∈ Ω → X i j = M i j }

end Audit.A10219s74
