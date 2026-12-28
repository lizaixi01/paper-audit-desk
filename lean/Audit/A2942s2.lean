import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2942s2

open scoped BigOperators

abbrev policy (S A : Type) := S → A → ℝ

noncomputable def isDist {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x : α, 0 ≤ p x) ∧ (∑ x : α, p x) = 1

noncomputable def isPolicy {S A : Type} [Fintype A] (π : policy S A) : Prop :=
  ∀ s : S, isDist (π s)

noncomputable def isTransition {S A : Type} [Fintype S] (P : S → A → S → ℝ) : Prop :=
  ∀ (s : S) (a : A), isDist (P s a)

noncomputable def policyCost {S A : Type} [Fintype A] (C : S → A → ℝ)
    (π : policy S A) (s : S) : ℝ :=
  ∑ a : A, π s a * C s a

noncomputable def stateDistAt {S A : Type} [Fintype S] [Fintype A]
    (mu0 : S → ℝ) (P : S → A → S → ℝ) (π : policy S A)
    (k : ℕ) : S → ℝ :=
  Nat.rec (motive := fun _ : ℕ => S → ℝ)
    mu0
    (fun _ prev s' =>
      ∑ s : S, prev s * (∑ a : A, π s a * P s a s'))
    k

noncomputable def stateDistExpert {S A : Type} [Fintype S] [Fintype A]
    (mu0 : S → ℝ) (P : S → A → S → ℝ) (e : S → A)
    (k : ℕ) : S → ℝ :=
  Nat.rec (motive := fun _ : ℕ => S → ℝ)
    mu0
    (fun _ prev s' =>
      ∑ s : S, prev s * P s (e s) s')
    k

noncomputable def averageStateDist {S A : Type} [Fintype S] [Fintype A]
    (mu0 : S → ℝ) (P : S → A → S → ℝ) (π : policy S A)
    (T : ℕ) (s : S) : ℝ :=
  ((T : ℝ)⁻¹) * (∑ k ∈ Finset.range T, stateDistAt mu0 P π k s)

noncomputable def averageLoss {S A : Type} [Fintype S] [Fintype A]
    (mu0 : S → ℝ) (P : S → A → S → ℝ)
    (loss : S → policy S A → ℝ) (π : policy S A) (T : ℕ) : ℝ :=
  ∑ s : S, averageStateDist mu0 P π T s * loss s π

noncomputable def qActionExpert {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (C : S → A → ℝ) (e : S → A)
    (n : ℕ) (s : S) (a : A) : ℝ :=
  Nat.rec (motive := fun _ : ℕ => S → A → ℝ)
    (fun _ _ => 0)
    (fun _ prev s a =>
      C s a + (∑ s' : S, P s a s' * prev s' (e s')))
    n s a

noncomputable def totalCostPolicy {S A : Type} [Fintype S] [Fintype A]
    (mu0 : S → ℝ) (P : S → A → S → ℝ) (C : S → A → ℝ)
    (π : policy S A) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T, (∑ s : S,
    stateDistAt mu0 P π k s * policyCost C π s)

noncomputable def totalCostExpert {S A : Type} [Fintype S] [Fintype A]
    (mu0 : S → ℝ) (P : S → A → S → ℝ) (C : S → A → ℝ)
    (e : S → A) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T, (∑ s : S,
    stateDistExpert mu0 P e k s * C s (e s))

noncomputable def zeroOneLoss {S A : Type} [Fintype A]
    (e : S → A) (π : policy S A) (s : S) : ℝ :=
  1 - π s (e s)

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A],
  ∀ (mu0 : S → ℝ) (P : S → A → S → ℝ) (C : S → A → ℝ)
    (loss : S → policy S A → ℝ) (e : S → A) (π : policy S A)
    (T : ℕ) (eps u : ℝ),
    isDist mu0 →
    isTransition P →
    isPolicy π →
    (∀ (s : S) (a : A), 0 ≤ C s a ∧ C s a ≤ 1) →
    (∀ (s : S) (p : policy S A), isPolicy p → zeroOneLoss e p s ≤ loss s p) →
    0 < T →
    averageLoss mu0 P loss π T = eps →
    (∀ (a : A) (k : ℕ), k < T → ∀ (s : S),
      stateDistAt mu0 P π k s > 0 →
      qActionExpert P C e (T - k) s a -
        qActionExpert P C e (T - k) s (e s) ≤ u) →
    totalCostPolicy mu0 P C π T ≤
      totalCostExpert mu0 P C e T + u * (T : ℝ) * eps

end Audit.A2942s2
