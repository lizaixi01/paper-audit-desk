import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s8

noncomputable def ds_count_sa {S A : Type} [Fintype S] [Fintype A]
    (cnt : S → A → S → ℕ) (s : S) (a : A) : ℕ :=
  ∑ t, cnt s a t

noncomputable def ds_count_s {S A : Type} [Fintype S] [Fintype A]
    (cnt : S → A → S → ℕ) (s : S) : ℕ :=
  ∑ a, ds_count_sa cnt s a

noncomputable def emp_transition {S A : Type} [Fintype S] [Fintype A]
    (cnt : S → A → S → ℕ) (s : S) (a : A) (t : S) : ℝ :=
  (cnt s a t : ℝ) / (ds_count_sa cnt s a : ℝ)

noncomputable def emp_behavior {S A : Type} [Fintype S] [Fintype A]
    (cnt : S → A → S → ℕ) (s : S) (a : A) : ℝ :=
  (ds_count_sa cnt s a : ℝ) / (ds_count_s cnt s : ℝ)

noncomputable def emp_reward {S A : Type} [Fintype S] [Fintype A]
    (cnt : S → A → S → ℕ) (rsum : S → A → ℝ) (s : S) (a : A) : ℝ :=
  rsum s a / (ds_count_sa cnt s a : ℝ)

def state_dist_step {S A : Type} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (rho₀ : S → ℝ) (π : S → A → ℝ) : ℕ → S → ℝ
  | 0 => rho₀
  | n + 1 => fun t => ∑ s, ∑ a, state_dist_step T rho₀ π n s * π s a * T s a t

noncomputable def disc_state_dist {S A : Type} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (γ : ℝ) (rho₀ : S → ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n, γ ^ n * state_dist_step T rho₀ π n s

noncomputable def return_J {S A : Type} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (rho₀ : S → ℝ) (π : S → A → ℝ) : ℝ :=
  (1 / (1 - γ)) * ∑ s, disc_state_dist T γ rho₀ π s * ∑ a, π s a * r s a

noncomputable def cql_div {S A : Type} [Fintype S] [Fintype A]
    (cnt : S → A → S → ℕ) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * (π s a / emp_behavior cnt s a - 1)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (rho₀ : S → ℝ)
    (cnt : S → A → S → ℕ) (rsum : S → A → ℝ)
    (π : S → A → ℝ) (C_r C_T Rmax δ : ℝ),
    0 < γ → γ < 1 →
    0 < δ → δ < 1 →
    0 < Rmax →
    0 ≤ C_r → 0 ≤ C_T →
    (∀ s a t, 0 ≤ T s a t) →
    (∀ s a, ∑ t, T s a t = 1) →
    (∀ s, 0 ≤ rho₀ s) → (∑ s, rho₀ s = 1) →
    (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s a, ds_count_sa cnt s a > 0 →
      |emp_reward cnt rsum s a - r s a| ≤ C_r / Real.sqrt (ds_count_sa cnt s a : ℝ)) →
    (∀ s a, ds_count_sa cnt s a > 0 →
      (∑ t, |emp_transition cnt s a t - T s a t|) ≤ C_T / Real.sqrt (ds_count_sa cnt s a : ℝ)) →
    |return_J (emp_transition cnt) (emp_reward cnt rsum) γ rho₀ π -
        return_J T r γ rho₀ π| ≤
      (C_r / (1 - γ) + γ * Rmax * C_T / (1 - γ) ^ 2) *
        ∑ s, disc_state_dist (emp_transition cnt) γ rho₀ π s *
          ((Real.sqrt (Fintype.card A : ℝ) / (ds_count_s cnt s : ℝ)) *
            Real.sqrt (cql_div cnt π s + 1))

end Audit.A3829s8
