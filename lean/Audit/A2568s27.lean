import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s27

/-- Euclidean 2-norm of a vector in ℂ^n. -/
noncomputable def vecnorm {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖x i‖ ^ 2)

/-- Operator norm of a matrix: max over unit vectors of the norm of Mx. -/
noncomputable def opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℂ, vecnorm x = 1 ∧ r = vecnorm (M.mulVec x)}

/-- A coordinate projection: diagonal matrix with 0/1 diagonal entries. -/
def isCoordProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ S : Fin n → Prop,
    (∀ i, (S i → P i i = 1) ∧ (¬ S i → P i i = 0)) ∧
    ∀ i j, i ≠ j → P i j = 0

/-- T is (r,ε)-paved: there exist coordinate projections P_1,...,P_r with
    sum equal to the identity and ‖P_i T P_i‖ ≤ ε ‖T‖ for all i. -/
def paved {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ Ps : Fin r → Matrix (Fin n) (Fin n) ℂ,
    (∀ k, isCoordProj (Ps k)) ∧
    (∑ k, Ps k) = 1 ∧
    ∀ k, opNorm (Ps k * T * Ps k) ≤ ε * opNorm T

def claim_1 : Prop :=
  ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ),
    T.IsHermitian →
    (∀ i, T i i = 0) →
    ∀ ε : ℝ, ε > 0 →
      ∃ r : ℕ, (r : ℝ) = (6 / ε) ^ 4 ∧ paved T r ε

end Audit.A2568s27
