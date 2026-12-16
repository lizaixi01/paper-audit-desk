import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4255

open scoped BigOperators

def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def PolicyExp {A : Type} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

structure MDPStruct (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

def IsStateDist {S : Type} [Fintype S] (d : S → ℝ) : Prop :=
  (∀ s, 0 ≤ d s) ∧ ∑ s, d s = 1

def IsPolicyFamily {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop := ∀ s, IsPolicy (π s)

def PushDist {S : Type} [Fintype S] (d : S → ℝ) (P : S → S → ℝ) : S → ℝ :=
  fun s' => ∑ s, d s * P s s'

def PolicyKernel {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) : S → S → ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

def PolicyReward {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) : S → ℝ :=
  fun s => ∑ a, π s a * M.reward s a

def DistIter {S : Type} [Fintype S] (d : S → ℝ) (P : S → S → ℝ) : ℕ → S → ℝ
  | 0 => d
  | n + 1 => PushDist (DistIter d P n) P

noncomputable def DiscountedOccupancy {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ) (γ : ℝ) : S → ℝ :=
  fun s => (1 - γ) * ∑' n : ℕ, γ ^ n * DistIter d0 (PolicyKernel M π) n s

noncomputable def DiscountedReturn {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ) (γ : ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s, DistIter d0 (PolicyKernel M π) n s * PolicyReward M π s

def Maximizes {S A : Type} [Fintype S] [Fintype A]
    (f : (S → A → ℝ) → ℝ) (p : S → A → ℝ) : Prop :=
  IsPolicyFamily p ∧ ∀ q, IsPolicyFamily q → f q ≤ f p

noncomputable def CQLPenaltySelf {A : Type} [Fintype A] (p β : A → ℝ) : ℝ :=
  ∑ a, p a * (p a / β a - 1)

noncomputable def CQLStatePenaltySelf {S A : Type} [Fintype S] [Fintype A]
    (π β : S → A → ℝ) (s : S) : ℝ := CQLPenaltySelf (π s) (β s)

noncomputable def CQLPenalizedObjective {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π β : S → A → ℝ) (d0 : S → ℝ) (γ α : ℝ) : ℝ :=
  DiscountedReturn M π d0 γ - α / (1 - γ) *
    ∑ s, DiscountedOccupancy M π d0 γ s * CQLStatePenaltySelf π β s

noncomputable def EmpiricalReward {S A : Type} [Fintype S] [Fintype A]
    (counts : S → A → ℕ) (samples : ∀ s a, Fin (counts s a) → ℝ) (s : S) (a : A) : ℝ :=
  (∑ i, samples s a i) / (counts s a : ℝ)

noncomputable def EmpiricalTrans {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (counts : S → A → ℕ) (next : ∀ s a, Fin (counts s a) → S) (s : S) (a : A) (s' : S) : ℝ :=
  (∑ i, if next s a i = s' then 1 else 0) / (counts s a : ℝ)

def IsEmpiricalMDP {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (Mhat : MDPStruct S A) (counts : S → A → ℕ) : Prop :=
  ∃ (samples : ∀ s a, Fin (counts s a) → ℝ) (next : ∀ s a, Fin (counts s a) → S),
    (∀ s a, 0 < counts s a) ∧
    Mhat.reward = EmpiricalReward counts samples ∧
    Mhat.trans = EmpiricalTrans counts next

noncomputable def SamplingTerm {S A : Type} [Fintype S] [Fintype A]
    (M Mhat : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ)
    (γ Cr CT Rmax : ℝ) (counts : S → A → ℕ) : ℝ :=
  (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
    ∑ s, DiscountedOccupancy Mhat π ρ γ s *
      (Real.sqrt (Fintype.card A) / Real.sqrt ((∑ a, counts s a : ℕ) : ℝ) *
        Real.sqrt (CQLStatePenaltySelf π β s + 1))

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (M Mhat : MDPStruct S A) (β πstar : S → A → ℝ) (ρ : S → ℝ)
    (γ α Cr CT Rmax : ℝ) (counts : S → A → ℕ),
    IsPolicyFamily β → (∀ s a, 0 < β s a) → IsStateDist ρ →
    0 < γ → γ < 1 → 0 ≤ α → 0 ≤ Cr → 0 ≤ CT → 0 ≤ Rmax →
    (∀ s a, |M.reward s a| ≤ Rmax) →
    IsEmpiricalMDP Mhat counts →
    (∀ s a, β s a * ((∑ a', counts s a' : ℕ) : ℝ) = (counts s a : ℝ)) →
    (∀ s a, |Mhat.reward s a - M.reward s a| ≤ Cr / Real.sqrt (counts s a : ℝ)) →
    (∀ s a, (∑ s', |Mhat.trans s a s' - M.trans s a s'|) ≤
      CT / Real.sqrt (counts s a : ℝ)) →
    Maximizes (CQLPenalizedObjective Mhat · β ρ γ α) πstar →
    DiscountedReturn M πstar ρ γ ≥ DiscountedReturn M β ρ γ -
      2 * SamplingTerm M Mhat πstar β ρ γ Cr CT Rmax counts +
        α / (1 - γ) * ∑ s, DiscountedOccupancy Mhat πstar ρ γ s *
          CQLStatePenaltySelf πstar β s

end Audit.A4255
