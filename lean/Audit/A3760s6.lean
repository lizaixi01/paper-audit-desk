import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3760s6

noncomputable def IsPolicy (S A : Type) [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a, π s a = 1)

structure MDP (S A : Type) where
  d0 : S → ℝ
  T : S → A → S → ℝ
  r : S → A → ℝ
  γ : ℝ

noncomputable def countSA (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (D.map fun x => if x.1 = s ∧ x.2.1 = a then (1 : ℝ) else 0).sum

noncomputable def countS (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) : ℝ :=
  (D.map fun x => if x.1 = s then (1 : ℝ) else 0).sum

noncomputable def rhat (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (D.map fun x => if x.1 = s ∧ x.2.1 = a then x.2.2.1 else 0).sum / countSA S A D s a

noncomputable def That (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  (D.map fun x => if x.1 = s ∧ x.2.1 = a ∧ x.2.2.2 = s' then (1 : ℝ) else 0).sum
    / countSA S A D s a

noncomputable def πhatβ (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  countSA S A D s a / countS S A D s

noncomputable def stateDist (S A : Type) [Fintype S] [Fintype A]
    (m : MDP S A) (π : S → A → ℝ) : ℕ → S → ℝ
  | 0 => m.d0
  | t + 1 => fun s' => ∑ s, stateDist S A m π t s * (∑ a, π s a * m.T s a s')

noncomputable def dOcc (S A : Type) [Fintype S] [Fintype A]
    (m : MDP S A) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, m.γ ^ t * stateDist S A m π t s

noncomputable def Eocc (S A : Type) [Fintype S] [Fintype A]
    (m : MDP S A) (π : S → A → ℝ) (f : S → ℝ) : ℝ :=
  ∑ s, dOcc S A m π s * f s

noncomputable def J (S A : Type) [Fintype S] [Fintype A] (m : MDP S A) (π : S → A → ℝ) : ℝ :=
  ∑' t : ℕ, m.γ ^ t * ∑ s, stateDist S A m π t s * ∑ a, π s a * m.r s a

noncomputable def DCQL (S A : Type) [Fintype A] (π : S → A → ℝ) (β : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * (π s a / β s a - 1)

noncomputable def Mhat (S A : Type) [DecidableEq S] [DecidableEq A]
    (M : MDP S A) (D : List (S × A × ℝ × S)) : MDP S A :=
  { d0 := M.d0, T := That S A D, r := rhat S A D, γ := M.γ }

noncomputable def CQLobj (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : MDP S A) (D : List (S × A × ℝ × S)) (α : ℝ) (π : S → A → ℝ) : ℝ :=
  J S A (Mhat S A M D) π
    - α / (1 - M.γ) * Eocc S A (Mhat S A M D) π (fun s => DCQL S A π (πhatβ S A D) s)

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : DecidableEq S) (_ : DecidableEq A)
    (M : MDP S A) (D : List (S × A × ℝ × S)) (C_r C_T R_max α δ : ℝ),
    0 < δ → δ < 1 →
    0 < M.γ → M.γ < 1 →
    (∀ s a, |M.r s a| ≤ R_max) →
    (∀ s a, 0 < countSA S A D s a →
      |rhat S A D s a - M.r s a| ≤ C_r / Real.sqrt (countSA S A D s a)) →
    (∀ s a, 0 < countSA S A D s a →
      ∑ s', |That S A D s a s' - M.T s a s'| ≤ C_T / Real.sqrt (countSA S A D s a)) →
    ∀ πstar : S → A → ℝ,
    IsPolicy S A πstar →
    (∀ π : S → A → ℝ, IsPolicy S A π →
      CQLobj S A M D α π ≤ CQLobj S A M D α πstar) →
    J S A M πstar ≥ J S A M (πhatβ S A D)
      - (2 * (C_r / (1 - M.γ) + M.γ * R_max * C_T / (1 - M.γ) ^ 2)
          * Eocc S A (Mhat S A M D) πstar
              (fun s => Real.sqrt (Fintype.card A) / Real.sqrt (countS S A D s)
                * Real.sqrt (DCQL S A πstar (πhatβ S A D) s + 1))
        - (J S A (Mhat S A M D) πstar - J S A (Mhat S A M D) (πhatβ S A D)))

end Audit.A3760s6
