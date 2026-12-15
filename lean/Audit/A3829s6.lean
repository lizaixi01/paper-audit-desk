import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s6

noncomputable def stateActionCount {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℕ :=
  (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).length

noncomputable def stateActionNextCount {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℕ :=
  (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length

noncomputable def stateCount {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) : ℕ :=
  (D.filter (fun t => decide (t.1 = s))).length

noncomputable def rewardSum {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  ((D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).map (fun t => t.2.2.1)).sum

noncomputable def empBehavior {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (stateActionCount D s a : ℝ) / (stateCount D s : ℝ)

noncomputable def empTrans {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  if stateActionCount D s a = 0 then 1 / (Fintype.card S : ℝ)
  else (stateActionNextCount D s a s' : ℝ) / (stateActionCount D s a : ℝ)

noncomputable def empReward {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  if stateActionCount D s a = 0 then 0
  else rewardSum D s a / (stateActionCount D s a : ℝ)

noncomputable def policyMatrix {S A : Type*} [Fintype A]
    (T : S → A → S → ℝ) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, π s a * T s a s'

noncomputable def policyReward {S A : Type*} [Fintype A]
    (r : S → A → ℝ) (π : S → A → ℝ) : S → ℝ :=
  fun s => ∑ a, π s a * r s a

noncomputable def occupancy {S : Type*} [Fintype S] [DecidableEq S]
    (γ : ℝ) (d0 : S → ℝ) (P : Matrix S S ℝ) : S → ℝ :=
  fun s => ∑' t : ℕ, γ ^ t * (Matrix.vecMul d0 (P ^ t)) s

noncomputable def discStateDist {S : Type*} [Fintype S] [DecidableEq S]
    (γ : ℝ) (d0 : S → ℝ) (P : Matrix S S ℝ) : S → ℝ :=
  fun s => (1 - γ) * occupancy γ d0 P s

noncomputable def mdpReturn {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (d0 : S → ℝ) (π : S → A → ℝ) : ℝ :=
  ∑ s, occupancy γ d0 (policyMatrix T π) s * policyReward r π s

noncomputable def DCQL {S A : Type*} [Fintype A]
    (π ρ : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * (π s a / ρ s a - 1)

noncomputable def cqlPenalizedObjective {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (γ : ℝ) (d0 : S → ℝ) (α : ℝ) (π : S → A → ℝ) : ℝ :=
  mdpReturn (empTrans D) (empReward D) γ d0 π
    - α * (1 / (1 - γ))
      * ∑ s, discStateDist γ d0 (policyMatrix (empTrans D) π) s * DCQL π (empBehavior D) s

def IsPolicy {S A : Type*} [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a, π s a = 1)

def IsTransition {S A : Type*} [Fintype S] (T : S → A → S → ℝ) : Prop :=
  (∀ s a s', 0 ≤ T s a s') ∧ (∀ s a, ∑ s', T s a s' = 1)

def IsStateDist {S : Type*} [Fintype S] (d0 : S → ℝ) : Prop :=
  (∀ s, 0 ≤ d0 s) ∧ ∑ s, d0 s = 1

def ConcEvent {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (Cr CT : ℝ)
    (D : List (S × A × ℝ × S)) : Prop :=
  ∀ s a, 0 < stateActionCount D s a →
    |empReward D s a - r s a| ≤ Cr / Real.sqrt (stateActionCount D s a : ℝ)
    ∧ ∑ s', |empTrans D s a s' - T s a s'| ≤ CT / Real.sqrt (stateActionCount D s a : ℝ)

def SafeImpEvent {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (d0 : S → ℝ)
    (Rmax Cr CT α : ℝ) (D : List (S × A × ℝ × S)) : Prop :=
  ∀ πstar : S → A → ℝ, IsPolicy πstar →
    (∀ π, IsPolicy π →
      cqlPenalizedObjective D γ d0 α π ≤ cqlPenalizedObjective D γ d0 α πstar) →
    mdpReturn T r γ d0 πstar ≥ mdpReturn T r γ d0 (empBehavior D)
      - (2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2)
          * ∑ s, discStateDist γ d0 (policyMatrix (empTrans D) πstar) s
              * (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (stateCount D s : ℝ)
                * Real.sqrt (DCQL πstar (empBehavior D) s + 1))
          - (mdpReturn (empTrans D) (empReward D) γ d0 πstar
            - mdpReturn (empTrans D) (empReward D) γ d0 (empBehavior D)))

def claim_1 : Prop :=
  ∀ (S A : Type*) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A]
    (Ω : Type*) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ Rmax δ Cr CT α : ℝ)
    (d0 : S → ℝ) (Dset : Ω → List (S × A × ℝ × S)),
    IsTransition T →
    (∀ s a, |r s a| ≤ Rmax) →
    γ ∈ Set.Ioo (0 : ℝ) 1 →
    δ ∈ Set.Ioo (0 : ℝ) 1 →
    IsStateDist d0 →
    0 ≤ α →
    MeasurableSet {ω : Ω | ConcEvent T r Cr CT (Dset ω)} →
    (1 - δ : ℝ) ≤ (P {ω : Ω | ConcEvent T r Cr CT (Dset ω)}).toReal →
    ∃ E : Set Ω, MeasurableSet E ∧ (1 - δ : ℝ) ≤ (P E).toReal ∧
      ∀ ω ∈ E, SafeImpEvent T r γ d0 Rmax Cr CT α (Dset ω)

end Audit.A3829s6
