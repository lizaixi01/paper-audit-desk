import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4284

def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def PolicyExp {A : Type} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

structure MDPStruct (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonNeg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

def IsPolicyFamily {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop := ∀ s, IsPolicy (π s)

noncomputable def Bellman {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + γ *
    ∑ s', M.trans s a s' * PolicyExp (π s') (q s')

noncomputable def TrueIter {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => Bellman M π γ (TrueIter M π γ q0 n)

noncomputable def NuCQLIter {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π β ν : S → A → ℝ) (γ α : ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => fun s a => Bellman M π γ (NuCQLIter M π β ν γ α q0 n) s a -
      α * ((π s a - ν s a) / β s a)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (π β ν : S → A → ℝ) (q0 : S → A → ℝ)
    (γ α : ℝ) (k : ℕ),
    IsPolicyFamily π → IsPolicyFamily β → (∀ s a, 0 < β s a) →
    IsPolicyFamily ν → 0 < γ → γ < 1 → 0 < α → 0 < k →
    (∀ s, PolicyExp (π s) (NuCQLIter M π β ν γ α q0 (k + 1) s) ≤
      PolicyExp (π s) (TrueIter M π γ q0 (k + 1) s)) →
    ν = β

def zeroMDP : MDPStruct Unit Bool where
  reward := fun _ _ => 0
  trans := fun _ _ _ => 1
  trans_nonNeg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def betaUniform : Unit → Bool → ℝ := fun _ _ => 1 / 2

noncomputable def nuPoint : Unit → Bool → ℝ := fun _ a =>
  if a = false then 1 else 0

noncomputable def qZero : Unit → Bool → ℝ := fun _ _ => 0

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hβ : IsPolicyFamily betaUniform := by
    intro s
    constructor
    · intro a; norm_num [betaUniform]
    · norm_num [betaUniform, Fintype.sum_bool]
  have hν : IsPolicyFamily nuPoint := by
    intro s
    constructor
    · intro a; cases a <;> norm_num [nuPoint]
    · norm_num [nuPoint, Fintype.sum_bool]
  have hβpos : ∀ s a, 0 < betaUniform s a := by
    intro s a; norm_num [betaUniform]
  have hbound : ∀ s, PolicyExp (betaUniform s)
      (NuCQLIter zeroMDP betaUniform betaUniform nuPoint (1 / 2) 1 qZero 2 s) ≤
      PolicyExp (betaUniform s) (TrueIter zeroMDP betaUniform (1 / 2) qZero 2 s) := by
    intro s
    norm_num [NuCQLIter, TrueIter, Bellman, zeroMDP, betaUniform, nuPoint,
      qZero, PolicyExp, Fintype.sum_bool]
  have heq := h Unit Bool zeroMDP betaUniform betaUniform nuPoint qZero
    (1 / 2) 1 1 hβ hβ hβpos hν (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hbound
  have hf := congrFun (congrFun heq PUnit.unit) false
  norm_num [nuPoint, betaUniform] at hf

end Audit.A4284
