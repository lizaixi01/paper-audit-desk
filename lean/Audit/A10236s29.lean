import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s29

noncomputable def screenedSize (n : ℕ) (γ : ℝ) : ℕ :=
  Nat.floor (γ * (n : ℝ))

def matVecCost (n p : ℕ) : ℕ :=
  p * n

def topSelectionCost (p d : ℕ) : ℕ :=
  p * d

def sisCost (n p d : ℕ) : ℕ :=
  matVecCost n p + topSelectionCost p d

def claim_1 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ C N : ℕ, 0 < C ∧ 0 < N ∧
      ∀ n p : ℕ, N ≤ n → N ≤ p →
        let d := screenedSize n γ
        d ≤ p → sisCost n p d ≤ C * (n * p)

end Audit.A10236s29
