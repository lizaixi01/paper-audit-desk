import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8767

def CQLPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def CQLPolicyFamily {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop := ∀ s, CQLPolicy (π s)

def CQLExpectation {A : Type} [Fintype A] (p f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

structure CQLModel (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a t, 0 ≤ trans s a t
  trans_sum : ∀ s a, ∑ t, trans s a t = 1

noncomputable def CQLBellman {S A : Type} [Fintype S] [Fintype A]
    (M : CQLModel S A) (π : S → A → ℝ) (γ : ℝ)
    (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + γ *
    ∑ t, M.trans s a t * CQLExpectation (π t) (q t)

noncomputable def CQLExactIter {S A : Type} [Fintype S] [Fintype A]
    (M : CQLModel S A) (π : S → A → ℝ) (γ : ℝ)
    (q0 : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => CQLBellman M π γ (CQLExactIter M π γ q0 n)

noncomputable def CQLNuIter {S A : Type} [Fintype S] [Fintype A]
    (M : CQLModel S A) (π β ν : S → A → ℝ) (γ α : ℝ)
    (q0 : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => fun s a =>
      CQLBellman M π γ (CQLNuIter M π β ν γ α q0 n) s a -
        α * ((π s a - ν s a) / β s a)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (β ν : S → A → ℝ),
    CQLPolicyFamily β → (∀ s a, 0 < β s a) → CQLPolicyFamily ν →
    (∀ (M : CQLModel S A) (π : S → A → ℝ) (q0 : S → A → ℝ)
      (γ α : ℝ) (k : ℕ),
      CQLPolicyFamily π → 0 < γ → γ < 1 → 0 < α → 0 < k →
      ∀ s, CQLExpectation (π s) (CQLNuIter M π β ν γ α q0 (k + 1) s) ≤
        CQLExpectation (π s) (CQLExactIter M π γ q0 (k + 1) s)) →
    ν = β

end Audit.A8767
