import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s5

def claim_1 : Prop :=
  ∀ (S A : Type*) [Fintype S] [Fintype A]
    (reward : S → A → ℝ)
    (transition : S → A → S → ℝ)
    (gamma : ℝ)
    (behavior : S → A → ℝ)
    (alpha : ℝ)
    (rho : S → ℝ)
    (d : (S → A → ℝ) → S → ℝ)
    (Qhat : (S → A → ℝ) → S → A → ℝ),
    0 < gamma → gamma < 1 →
    (∀ π : S → A → ℝ,
      (∀ π' : S → A → ℝ,
        ∑ s : S, rho s * ∑ a : A, π s a * Qhat π s a ≥
          ∑ s : S, rho s * ∑ a : A, π' s a * Qhat π' s a) ↔
      (∀ π' : S → A → ℝ,
        let J_pi := ∑ s : S, d π s * ∑ a : A, π s a * reward s a
        let J_pi' := ∑ s : S, d π' s * ∑ a : A, π' s a * reward s a
        let D_pi := ∑ s : S, d π s * ∑ a : A, π s a * (if behavior s a = 0 then 0 else π s a / behavior s a - 1)
        let D_pi' := ∑ s : S, d π' s * ∑ a : A, π' s a * (if behavior s a = 0 then 0 else π' s a / behavior s a - 1)
        J_pi - alpha / (1 - gamma) * D_pi ≥ J_pi' - alpha / (1 - gamma) * D_pi'))

end Audit.A3829s5
