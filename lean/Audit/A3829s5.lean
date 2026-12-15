import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s5

noncomputable def ValidPolicy (S A : Type) [Fintype A] (p : S → A → ℝ) : Prop :=
  (∀ s : S, ∑ a : A, p s a = 1) ∧ (∀ s : S, ∀ a : A, 0 ≤ p s a)

noncomputable def DCQL (S A : Type) [Fintype A] (p pib : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, p s a * (p s a / pib s a - 1)

noncomputable def VhatValue (S A : Type) [Fintype A] (Qhat : (S → A → ℝ) → S → A → ℝ) (p : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, p s a * Qhat p s a

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (γ α : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pib : S → A → ℝ)
    (hpib : ValidPolicy S A pib)
    (hpib_pos : ∀ s : S, ∀ a : A, 0 < pib s a)
    (Qhat : (S → A → ℝ) → S → A → ℝ)
    (rho : S → ℝ)
    (hrho_sum : ∑ s : S, rho s = 1)
    (hrho_nonneg : ∀ s : S, 0 ≤ rho s)
    (JhatM : (S → A → ℝ) → ℝ)
    (dMhat : (S → A → ℝ) → S → ℝ)
    (hdMhat_sum : ∀ p : S → A → ℝ, ValidPolicy S A p → ∑ s : S, dMhat p s = 1)
    (hdMhat_nonneg : ∀ p : S → A → ℝ, ValidPolicy S A p → ∀ s : S, 0 ≤ dMhat p s)
    (pstar : S → A → ℝ), ValidPolicy S A pstar →
      ((∀ p : S → A → ℝ, ValidPolicy S A p →
          (∑ s : S, rho s * VhatValue S A Qhat p s) ≤
          (∑ s : S, rho s * VhatValue S A Qhat pstar s)) ↔
       (∀ p : S → A → ℝ, ValidPolicy S A p →
          (JhatM p - α / (1 - γ) * (∑ s : S, dMhat p s * DCQL S A p pib s)) ≤
          (JhatM pstar - α / (1 - γ) * (∑ s : S, dMhat pstar s * DCQL S A pstar pib s))))

end Audit.A3829s5
