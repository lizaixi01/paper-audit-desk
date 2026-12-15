import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s7

noncomputable def DCQL {S A : Type} [Fintype A] (π β : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * (π s a / β s a - 1)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A],
    ∀ (J : (S → A → ℝ) → ℝ)
      (Jhat : (S → A → ℝ) → ℝ)
      (d : (S → A → ℝ) → S → ℝ)
      (πhatβ : S → A → ℝ)
      (count : S → ℝ)
      (C_rδ C_Tδ Rmax γ α : ℝ),
      let obj : (S → A → ℝ) → ℝ :=
        fun π => Jhat π - α / (1 - γ) * ∑ s, d π s * DCQL π πhatβ s;
      ∀ πstar : S → A → ℝ,
        (∀ π : S → A → ℝ, obj π ≤ obj πstar) →
        J πstar ≥
          J πhatβ
            - 2 * (C_rδ / (1 - γ) + γ * Rmax * C_Tδ / (1 - γ) ^ 2)
                * ∑ s, d πstar s
                    * (Real.sqrt (Fintype.card A) / Real.sqrt (count s)
                        * Real.sqrt (DCQL πstar πhatβ s + 1))
            + α / (1 - γ) * ∑ s, d πstar s * DCQL πstar πhatβ s

end Audit.A3829s7
