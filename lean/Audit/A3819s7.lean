import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3819s7

noncomputable def stateMarginal {S A : Type*} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (π : S → A → ℝ) (d0 : S → ℝ) : ℕ → S → ℝ
  | 0 => d0
  | (n + 1) => fun s' =>
      ∑ s : S, ∑ a : A, stateMarginal T π d0 n s * π s a * T s a s'

noncomputable def discountedStateDist {S A : Type*} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (π : S → A → ℝ) (γ : ℝ) (d0 : S → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * stateMarginal T π d0 n s

noncomputable def policyReturn {S A : Type*} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (d0 : S → ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n *
    ∑ s : S, stateMarginal T π d0 n s * ∑ a : A, π s a * r s a

def isPolicy {S A : Type*} [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a : A, π s a = 1)

def countSA {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℕ :=
  (D.filter (fun t : S × A × ℝ × S => decide (t.1 = s ∧ t.2.1 = a))).length

def countS {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) : ℕ :=
  (D.filter (fun t : S × A × ℝ × S => decide (t.1 = s))).length

def countSAS {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℕ :=
  (D.filter (fun t : S × A × ℝ × S =>
    decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length

noncomputable def empReward {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  ((D.filter (fun t : S × A × ℝ × S => decide (t.1 = s ∧ t.2.1 = a))).map
    (fun t : S × A × ℝ × S => t.2.2.1)).sum / (countSA D s a : ℝ)

noncomputable def empTrans {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  (countSAS D s a s' : ℝ) / (countSA D s a : ℝ)

noncomputable def empBehavior {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (countSA D s a : ℝ) / (countS D s : ℝ)

noncomputable def dCQL {S A : Type*} [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * (π s a / empBehavior D s a - 1)

noncomputable def cqlObjective {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (γ : ℝ) (d0 : S → ℝ) (α : ℝ) (π : S → A → ℝ) : ℝ :=
  policyReturn (empTrans D) (empReward D) π γ d0
    - α * (1 / (1 - γ)) *
      ∑ s : S, discountedStateDist (empTrans D) π γ d0 s * dCQL D π s

def claim_1 : Prop :=
  ∀ (S A : Type*) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A],
  ∀ (T : S → A → S → ℝ) (r : S → A → ℝ) (γ Rmax δ Cr CT α : ℝ)
    (d0 : S → ℝ) (D : List (S × A × ℝ × S)) (πstar : S → A → ℝ),
    (∀ s a s', 0 ≤ T s a s') →
    (∀ s a, ∑ s' : S, T s a s' = 1) →
    (∀ s a, |r s a| ≤ Rmax) →
    0 < Rmax →
    0 < γ → γ < 1 →
    0 < δ → δ < 1 →
    0 ≤ Cr → 0 ≤ CT →
    0 < α →
    (∀ s, 0 ≤ d0 s) →
    (∑ s : S, d0 s = 1) →
    (∀ s a, 0 < countSA D s a →
      |empReward D s a - r s a| ≤ Cr / Real.sqrt (countSA D s a : ℝ)) →
    (∀ s a, 0 < countSA D s a →
      ∑ s' : S, |empTrans D s a s' - T s a s'| ≤ CT / Real.sqrt (countSA D s a : ℝ)) →
    (∀ s a, 0 < countS D s → 0 < empBehavior D s a) →
    isPolicy πstar →
    (∀ π : S → A → ℝ, isPolicy π →
      cqlObjective D γ d0 α π ≤ cqlObjective D γ d0 α πstar) →
    policyReturn T r πstar γ d0 ≥
      policyReturn T r (empBehavior D) γ d0
        - 2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
          ∑ s : S, discountedStateDist (empTrans D) πstar γ d0 s *
            (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (countS D s : ℝ) *
              Real.sqrt (dCQL D πstar s + 1))
        + α * (1 / (1 - γ)) *
          ∑ s : S, discountedStateDist (empTrans D) πstar γ d0 s * dCQL D πstar s

end Audit.A3819s7
