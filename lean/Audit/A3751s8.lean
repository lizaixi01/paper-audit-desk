import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3751s8

structure CQLMDP (S A : Type*) [Fintype S] [Fintype A] where
  trans : S → A → S → ℝ
  reward : S → A → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

structure CQLPolicy (S A : Type*) [Fintype S] [Fintype A] where
  prob : S → A → ℝ
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  prob_sum : ∀ s, ∑ a, prob s a = 1

noncomputable def cqlStateDist {S A : Type*} [Fintype S] [Fintype A]
    (M : CQLMDP S A) (π : CQLPolicy S A) (d₀ : S → ℝ) (n : ℕ) (s : S) : ℝ :=
  match n with
  | 0 => d₀ s
  | n + 1 => ∑ s₀, ∑ a, cqlStateDist M π d₀ n s₀ * π.prob s₀ a * M.trans s₀ a s

noncomputable def cqlReturn {S A : Type*} [Fintype S] [Fintype A]
    (M : CQLMDP S A) (π : CQLPolicy S A) (d₀ : S → ℝ) (γ : ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s, ∑ a,
    cqlStateDist M π d₀ n s * π.prob s a * M.reward s a

noncomputable def cqlDiscountedStateDist {S A : Type*} [Fintype S] [Fintype A]
    (M : CQLMDP S A) (π : CQLPolicy S A) (d₀ : S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * cqlStateDist M π d₀ n s

noncomputable def cqlD {S A : Type*} [Fintype S] [Fintype A]
    (π βhat : CQLPolicy S A) (s : S) : ℝ :=
  ∑ a, π.prob s a * (π.prob s a / βhat.prob s a - 1)

def claim_1 : Prop :=
  ∀ (S A : Type*) [Fintype S] [Fintype A]
    (M Mhat : CQLMDP S A) (π βhat : CQLPolicy S A)
    (d₀ : S → ℝ) (Dcount : S → ℕ)
    (γ Rmax Cr CT δ : ℝ),
    γ ∈ Set.Ioo (0 : ℝ) 1 →
    δ ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ s, 0 ≤ d₀ s) →
    (∑ s, d₀ s) = 1 →
    (∀ s a, |M.reward s a| ≤ Rmax) →
    (∀ s a, |Mhat.reward s a| ≤ Rmax) →
    |cqlReturn Mhat π d₀ γ - cqlReturn M π d₀ γ| ≤
      (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
        ∑ s, cqlDiscountedStateDist Mhat π d₀ γ s *
          (Real.sqrt (Fintype.card A : ℝ) / (Dcount s : ℝ) *
            Real.sqrt (cqlD π βhat s + 1))

end Audit.A3751s8
