import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3764s8

noncomputable def stateDist {S A : Type} [Fintype S] [Fintype A]
    (d0 : S → ℝ) (P : S → A → S → ℝ) (pi : S → A → ℝ) : ℕ → S → ℝ
  | 0, s => d0 s
  | t + 1, s' => ∑ s, ∑ a, stateDist d0 P pi t s * pi s a * P s a s'

noncomputable def expectedRewardAt {S A : Type} [Fintype S] [Fintype A]
    (d0 : S → ℝ) (P : S → A → S → ℝ) (r : S → A → ℝ) (pi : S → A → ℝ)
    (t : ℕ) : ℝ :=
  ∑ s, ∑ a, stateDist d0 P pi t s * pi s a * r s a

noncomputable def returnJ {S A : Type} [Fintype S] [Fintype A]
    (d0 : S → ℝ) (P : S → A → S → ℝ) (r : S → A → ℝ) (pi : S → A → ℝ)
    (gamma : ℝ) : ℝ :=
  ∑' t : ℕ, gamma ^ t * expectedRewardAt d0 P r pi t

noncomputable def discountedOccupancy {S A : Type} [Fintype S] [Fintype A]
    (d0 : S → ℝ) (P : S → A → S → ℝ) (pi : S → A → ℝ)
    (gamma : ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, gamma ^ t * stateDist d0 P pi t s

noncomputable def countState {S A : Type} [DecidableEq S]
    (D : Multiset (S × A × ℝ × S)) (s : S) : ℝ :=
  ((D.filter (fun x => x.1 = s)).card : ℝ)

noncomputable def countStateAction {S A : Type} [DecidableEq S] [DecidableEq A]
    (D : Multiset (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  ((D.filter (fun x => x.1 = s ∧ x.2.1 = a)).card : ℝ)

noncomputable def empiricalBehavior {S A : Type} [DecidableEq S] [DecidableEq A]
    (D : Multiset (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  countStateAction D s a / countState D s

noncomputable def empiricalReward {S A : Type} [DecidableEq S] [DecidableEq A]
    (D : Multiset (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (((D.filter (fun x => x.1 = s ∧ x.2.1 = a)).map (fun x => x.2.2.1)).sum) /
    countStateAction D s a

noncomputable def empiricalTransition {S A : Type} [DecidableEq S] [DecidableEq A]
    (D : Multiset (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  (((D.filter (fun x => x.1 = s ∧ x.2.1 = a ∧ x.2.2.2 = s')).card : ℝ)) /
    countStateAction D s a

noncomputable def dCQL {S A : Type} [Fintype A]
    (pi : S → A → ℝ) (behavior : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, pi s a * (pi s a / behavior s a - 1)

def claim_1 : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A],
    ∀ (d0 : S → ℝ) (T : S → A → S → ℝ) (r : S → A → ℝ)
      (gamma Rmax C_r_delta C_T_delta delta : ℝ)
      (D : Multiset (S × A × ℝ × S)) (pi : S → A → ℝ),
      0 < gamma ∧ gamma < 1 ∧
      0 ≤ Rmax ∧
      (∀ s a, |r s a| ≤ Rmax) ∧
      (∀ s, 0 ≤ d0 s) ∧ (∑ s, d0 s = 1) ∧
      (∀ s a, 0 ≤ pi s a) ∧ (∀ s, ∑ a, pi s a = 1) ∧
      (∀ s a s', 0 ≤ T s a s') ∧
      (∀ s a, ∑ s', T s a s' = 1) ∧
      0 ≤ C_r_delta ∧ 0 ≤ C_T_delta ∧
      0 < delta ∧ delta < 1 →
      |returnJ d0 (empiricalTransition D) (empiricalReward D) pi gamma -
          returnJ d0 T r pi gamma| ≤
        (C_r_delta / (1 - gamma) +
          gamma * Rmax * C_T_delta / (1 - gamma) ^ 2) *
        (∑ s, discountedOccupancy d0 (empiricalTransition D) pi gamma s *
          (Real.sqrt (Fintype.card A : ℝ) / countState D s *
            Real.sqrt (dCQL pi (empiricalBehavior D) s + 1)))

end Audit.A3764s8
