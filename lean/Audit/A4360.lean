import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4360

open scoped BigOperators Matrix

def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def PolicyExp {A : Type} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

noncomputable def CQLPenalty {A : Type} [Fintype A] (p ν β : A → ℝ) : ℝ :=
  ∑ a, p a * ((p a - ν a) / β a)

structure MDPStruct (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

def IsPolicyFamily {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop := ∀ s, IsPolicy (π s)

noncomputable def Bellman {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + γ *
    ∑ s', M.trans s a s' * PolicyExp (π s') (q s')

def Maximizes {S A : Type} [Fintype S] [Fintype A]
    (f : (S → A → ℝ) → ℝ) (p : S → A → ℝ) : Prop :=
  IsPolicyFamily p ∧ ∀ q, IsPolicyFamily q → f q ≤ f p

noncomputable def CQLStatePenalty {S A : Type} [Fintype S] [Fintype A]
    (π β : S → A → ℝ) (s : S) : ℝ := CQLPenalty (π s) (β s) (β s)

def PolicyKernelMatrix {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

noncomputable def MatrixDistAt {S : Type} [Fintype S] [DecidableEq S]
    (K : Matrix S S ℝ) (d0 : S → ℝ) (n : ℕ) : S → ℝ := d0 ᵥ* K ^ n

noncomputable def MatrixDiscountedReturn {S : Type} [Fintype S] [DecidableEq S]
    (γ : ℝ) (K : Matrix S S ℝ) (d0 r : S → ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s, MatrixDistAt K d0 n s * r s

noncomputable def MatrixOccupancy {S : Type} [Fintype S] [DecidableEq S]
    (γ : ℝ) (K : Matrix S S ℝ) (d0 : S → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * MatrixDistAt K d0 n s

noncomputable def CQLPenalizedObjectiveMatrix {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) : ℝ :=
  MatrixDiscountedReturn γ (PolicyKernelMatrix M π) ρ
    (fun s => ∑ a, π s a * M.reward s a) -
    α * (1 / (1 - γ)) *
      ∑ s, MatrixOccupancy γ (PolicyKernelMatrix M π) ρ s * CQLStatePenalty π β s

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (β πstar : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ),
    IsPolicyFamily β → (∀ s a, 0 < β s a) →
    (∀ s, 0 ≤ ρ s) → (∑ s, ρ s = 1) → 0 < γ → γ < 1 →
    ((∃ QhatOf : (S → A → ℝ) → S → A → ℝ,
      ∀ π : S → A → ℝ, IsPolicyFamily π → ∀ s a,
        QhatOf π s a = Bellman M π γ (QhatOf π) s a -
          α * ((π s a - β s a) / β s a)) →
    ∀ QhatOf : (S → A → ℝ) → S → A → ℝ,
      (∀ π : S → A → ℝ, IsPolicyFamily π → ∀ s a,
        QhatOf π s a = Bellman M π γ (QhatOf π) s a -
          α * ((π s a - β s a) / β s a)) →
      (Maximizes (fun π => ∑ s, ρ s * PolicyExp (π s) (QhatOf π s)) πstar ↔
        Maximizes (CQLPenalizedObjectiveMatrix M · β ρ γ α) πstar))

end Audit.A4360
