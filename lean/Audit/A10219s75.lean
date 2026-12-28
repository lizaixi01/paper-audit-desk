import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s75

noncomputable def D_n (n : ℕ) : ℕ :=
  Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2}

def fullColRank {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∃ B : Matrix (Fin r) (Fin n) ℝ,
    B * A = (1 : Matrix (Fin r) (Fin r) ℝ)

noncomputable def gramTangentDim (n r : ℕ)
    (A : Matrix (Fin n) (Fin r) ℝ) : ℕ :=
  Module.finrank ℝ
    (Submodule.span ℝ
      {X : Matrix (Fin n) (Fin n) ℝ |
        ∃ H : Matrix (Fin n) (Fin r) ℝ,
          X = A * Matrix.transpose H + H * Matrix.transpose A})

def claim_1 : Prop :=
  (∀ n : ℕ, D_n n = n * (n + 1) / 2) ∧
  (∀ n r : ℕ, r ≤ n →
    ∀ A : Matrix (Fin n) (Fin r) ℝ,
      fullColRank A →
        gramTangentDim n r A = n * r - r * (r - 1) / 2)

end Audit.A10219s75
