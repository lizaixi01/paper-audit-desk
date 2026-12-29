import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10800s1

def claim_1 : Prop :=
  ∀ (n m k : ℕ), m < n → ∀ (hkn : k < n),
    ∀ (V : Matrix (Fin n) (Fin n) ℝ)
      (Ψ : Matrix (Fin m) (Fin n) ℝ),
      let Vk : Matrix (Fin n) (Fin k) ℝ :=
        fun i j => V i (Fin.castLE (Nat.le_of_lt hkn) j)
      V.det ≠ 0 →
      Matrix.rank (Ψ * Vk) = k →
      ∃ U : Matrix (Fin k) (Fin m) ℝ,
        U * Ψ * Vk = 1 ∧
        ∀ x : Fin n → ℝ,
          (∃ c : Fin k → ℝ, x = Vk.mulVec c) →
          ((Vk * U * Ψ).mulVec x) = x

end Audit.A10800s1
