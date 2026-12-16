import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s27

noncomputable def opNormC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

def isCoordProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ S : Finset (Fin n), P = Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)

def canBePaved {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ P : Fin r → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, isCoordProj (P i)) ∧
    (∑ i, P i) = 1 ∧
    ∀ i, opNormC (P i * T * P i) ≤ ε * opNormC T

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ),
      T.IsHermitian → (∀ i, T i i = 0) →
      canBePaved T ⌈(6 / ε) ^ 4⌉₊ ε

end Audit.A2568s27
