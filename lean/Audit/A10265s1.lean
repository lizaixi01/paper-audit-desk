import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s1

def IsDeepNetworkEvaluation
    (N_l : ℕ) (d : ℕ → ℕ)
    (W : (l : Fin (N_l - 1)) → Matrix (Fin (d (l.val + 2))) (Fin (d (l.val + 1))) ℝ)
    (x : Fin (d 1) → ℝ) (y : Fin (d N_l) → ℝ) : Prop :=
  ∃ v : (l : ℕ) → (Fin (d l) → ℝ),
    v 1 = x ∧
    (∀ l : Fin (N_l - 1), v (l.val + 2) = (W l).mulVec (v (l.val + 1))) ∧
    v N_l = y

def claim_1 : Prop :=
  ∀ (N_l : ℕ), 0 < N_l →
  ∀ (d : ℕ → ℕ)
    (W : (l : Fin (N_l - 1)) → Matrix (Fin (d (l.val + 2))) (Fin (d (l.val + 1))) ℝ),
    ∃ M : Matrix (Fin (d N_l)) (Fin (d 1)) ℝ,
      (∀ x : Fin (d 1) → ℝ, ∃ y : Fin (d N_l) → ℝ,
        IsDeepNetworkEvaluation N_l d W x y) ∧
      (∀ (x : Fin (d 1) → ℝ) (y : Fin (d N_l) → ℝ),
        IsDeepNetworkEvaluation N_l d W x y → y = M.mulVec x)

end Audit.A10265s1
