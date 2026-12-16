import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3819s6

noncomputable def stateProbAt {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (T : S → A → S → ℝ) (π : S → A → ℝ) : ℕ → S → S → ℝ
  | 0, s0, s => if s = s0 then 1 else 0
  | (n + 1), s0, s =>
      ∑ x : S, ∑ a : A, stateProbAt T π n s0 x * π x a * T x a s

noncomputable def valueFun {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (γ : ℝ) (T : S → A → S → ℝ) (r : S → A → ℝ)
    (π : S → A → ℝ) (s : S) : ℝ :=
  ∑' n : ℕ, γ ^ n *
    ∑ x : S, ∑ a : A, stateProbAt T π n s x * π x a * r x a

noncomputable def returnFun {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (init : S → ℝ) (γ : ℝ) (T : S → A → S → ℝ)
    (r : S → A → ℝ) (π : S → A → ℝ) : ℝ :=
  ∑ s : S, init s * valueFun γ T r π s

noncomputable def discMarginalDist {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] (γ : ℝ) (init : S → ℝ) (T : S → A → S → ℝ)
    (π : S → A → ℝ) (s : S) : ℝ :=
  (1 - γ) *
    ∑' n : ℕ, γ ^ n *
      ∑ s0 : S, init s0 * stateProbAt T π n s0 s

noncomputable def dcql {S A : Type} [Fintype A]
    (π β : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * (π s a / β s a - 1)

noncomputable def countState {S A : Type} [DecidableEq S] {N : ℕ}
    (seq : Fin N → S × A × S) (s : S) : ℝ :=
  ((Finset.univ.filter fun i => (seq i).1 = s).card : ℝ)

noncomputable def countSA {S A : Type} [DecidableEq S] [DecidableEq A]
    {N : ℕ} (seq : Fin N → S × A × S) (s : S) (a : A) : ℝ :=
  ((Finset.univ.filter fun i =>
    (seq i).1 = s ∧ (seq i).2.1 = a).card : ℝ)

noncomputable def empTrans {S A : Type} [DecidableEq S] [DecidableEq A]
    {N : ℕ} (seq : Fin N → S × A × S) (s : S) (a : A)
    (s' : S) : ℝ :=
  ((Finset.univ.filter fun i =>
    (seq i).1 = s ∧ (seq i).2.1 = a ∧ (seq i).2.2 = s').card : ℝ) /
    countSA seq s a

noncomputable def empBehavior {S A : Type} [DecidableEq S] [DecidableEq A]
    {N : ℕ} (seq : Fin N → S × A × S) (s : S) (a : A) : ℝ :=
  countSA seq s a / countState seq s

noncomputable def empReward {S A : Type} [DecidableEq S] [DecidableEq A]
    {N : ℕ} (seq : Fin N → S × A × S) (r : S → A → ℝ)
    (s : S) (a : A) : ℝ :=
  (∑ i : Fin N,
    if (seq i).1 = s ∧ (seq i).2.1 = a then
      r (seq i).1 (seq i).2.1
    else 0) / countSA seq s a

noncomputable def zetaVal {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] (γ Rmax Cr CT acard : ℝ) (init : S → ℝ)
    (empT : S → A → S → ℝ) (empR : S → A → ℝ)
    (πstar βhat : S → A → ℝ) (dcount : S → ℝ) : ℝ :=
  2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
      (∑ s : S, discMarginalDist γ init empT πstar s *
        (Real.sqrt acard / Real.sqrt (dcount s) *
          Real.sqrt (dcql πstar βhat s + 1))) -
    (returnFun init γ empT empR πstar -
      returnFun init γ empT empR βhat)

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A],
  ∀ (T : S → A → S → ℝ) (r : S → A → ℝ) (β : S → A → ℝ)
    (dB init : S → ℝ) (γ Rmax Cr CT δ α : ℝ),
    γ ∈ Set.Ioo (0 : ℝ) 1 →
    δ ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s, ∑ a : A, β s a = 1) →
    (∀ s a, ∑ s' : S, T s a s' = 1) →
    (∑ s : S, dB s = 1) →
    (∑ s : S, init s = 1) →
    ∀ (N : ℕ) (πstar : (Fin N → S × A × S) → S → A → ℝ),
      (∀ seq (π : S → A → ℝ),
        returnFun init γ (empTrans seq) (empReward seq r) π -
            α * (1 / (1 - γ)) *
              ∑ s : S,
                discMarginalDist γ init (empTrans seq) π s *
                  dcql π (empBehavior seq) s ≤
        returnFun init γ (empTrans seq) (empReward seq r) (πstar seq) -
          α * (1 / (1 - γ)) *
            ∑ s : S,
              discMarginalDist γ init (empTrans seq) (πstar seq) s *
                dcql (πstar seq) (empBehavior seq) s) →
      (1 - δ ≤
        ∑ seq : Fin N → S × A × S,
          if returnFun init γ T r (πstar seq) ≥
                returnFun init γ T r (empBehavior seq) -
                  zetaVal γ Rmax Cr CT (Fintype.card A : ℝ) init
                    (empTrans seq) (empReward seq r) (πstar seq)
                    (empBehavior seq) (countState seq)
          then
            ∏ i : Fin N,
              dB (seq i).1 * β (seq i).1 (seq i).2.1 *
                T (seq i).1 (seq i).2.1 (seq i).2.2
          else 0) ∧
      (∀ seq : Fin N → S × A × S,
        α * (1 / (1 - γ)) *
            ∑ s : S,
              discMarginalDist γ init (empTrans seq) (πstar seq) s *
                dcql (πstar seq) (empBehavior seq) s ≤
        returnFun init γ (empTrans seq) (empReward seq r) (πstar seq) -
          returnFun init γ (empTrans seq) (empReward seq r) (empBehavior seq))

end Audit.A3819s6
