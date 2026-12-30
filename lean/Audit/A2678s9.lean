import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s9

noncomputable def vecNorm {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)

noncomputable def matrixOpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ x : Fin n → ℂ, vecNorm x = 1 ∧ r = vecNorm (M.mulVec x) }

def isDiagonalProjection {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ j k : Fin n, j ≠ k → P j k = 0) ∧ P * P = P ∧ P.IsHermitian

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ r : ℕ, 0 < r ∧
      ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ),
        T.IsHermitian →
        (∀ i : Fin n, T i i = 0) →
        ∃ P : Fin r → Matrix (Fin n) (Fin n) ℂ,
          (∀ i : Fin r, isDiagonalProjection (P i)) ∧
          (∑ i : Fin r, P i) = 1 ∧
          (∀ i : Fin r, matrixOpNorm (P i * T * P i) ≤ ε * matrixOpNorm T)

end Audit.A2678s9
