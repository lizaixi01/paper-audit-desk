import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3819s8

noncomputable def D_CQL_func (S A : Type*) [Fintype A]
    (π πβ : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * (π s a / πβ s a - 1)

noncomputable def P_pi (S A : Type*) [Fintype A]
    (π : S → A → ℝ) (T : S → A → S → ℝ) (s s' : S) : ℝ :=
  ∑ a : A, π s a * T s a s'

noncomputable def matPow (S : Type*) [Fintype S] (M : S → S → ℝ) (n : ℕ) (s s' : S) : ℝ :=
  (M ^ n) s s'

noncomputable def d_pi (S : Type*) [Fintype S]
    (d₀ : S → ℝ) (P : S → S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * ∑ s₀ : S, d₀ s₀ * matPow S P n s₀ s

noncomputable def J_func (S A : Type*) [Fintype S] [Fintype A]
    (d : S → ℝ) (π : S → A → ℝ) (r : S → A → ℝ) (γ : ℝ) : ℝ :=
  (1 / (1 - γ)) * ∑ s : S, d s * ∑ a : A, π s a * r s a

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type*) [Fintype S] [Fintype A],
  ∀ (T_M : S → A → S → ℝ) (r_M : S → A → ℝ) (d₀ : S → ℝ),
  ∀ (T_hat : S → A → S → ℝ) (r_hat : S → A → ℝ) (d₀_hat : S → ℝ),
  ∀ (πβ_hat : S → A → ℝ) (count_D : S → ℕ),
  ∀ (γ R_max C_r C_T δ : ℝ),
  ∀ (π : S → A → ℝ),
  (0 < γ) ∧ (γ < 1) ∧ (0 < R_max) ∧ (0 < δ) ∧ (δ < 1) ∧
  (0 < C_r) ∧ (0 < C_T) ∧
  (∀ s a, 0 ≤ πβ_hat s a) ∧ (∀ s, ∑ a : A, πβ_hat s a = 1) ∧
  (∀ s, 0 < (count_D s : ℝ)) ∧
  (∀ s a, 0 ≤ T_M s a) ∧ (∀ s a, ∑ s' : S, T_M s a s' = 1) ∧
  (∀ s a, |r_M s a| ≤ R_max) ∧
  (∀ s a, 0 ≤ T_hat s a) ∧ (∀ s a, ∑ s' : S, T_hat s a s' = 1) ∧
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a : A, π s a = 1) ∧
  (d₀_hat = d₀) ∧
  (∀ s a s', T_hat s a s' = ∑ b : A, πβ_hat s b * T_M s a s') ∧
  (∀ s a, r_hat s a = r_M s a) ∧
  (∀ s a, πβ_hat s a > 0) →
  |J_func S A (d_pi S d₀_hat (fun s s' => P_pi S A π T_hat s s') γ) π r_hat γ
    - J_func S A (d_pi S d₀ (fun s s' => P_pi S A π T_M s s') γ) π r_M γ|
  ≤ (C_r / (1 - γ) + γ * R_max * C_T / (1 - γ) ^ 2)
    * ∑ s : S, d_pi S d₀_hat (fun s' s'' => P_pi S A π T_hat s' s'') γ s
      * (Real.sqrt (Fintype.card A) / (count_D s : ℝ))
      * Real.sqrt (D_CQL_func S A π πβ_hat s + 1)

end Audit.A3819s8
