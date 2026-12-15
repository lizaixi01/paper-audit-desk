import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s7

noncomputable def saCount {nS nA : ℕ}
    (D : List (Fin nS × Fin nA × ℝ × Fin nS)) (s : Fin nS) (a : Fin nA) : ℕ :=
  (D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length

noncomputable def sCount {nS nA : ℕ}
    (D : List (Fin nS × Fin nA × ℝ × Fin nS)) (s : Fin nS) : ℕ :=
  (D.filter (fun t => t.1 = s)).length

noncomputable def sasCount {nS nA : ℕ}
    (D : List (Fin nS × Fin nA × ℝ × Fin nS)) (s : Fin nS) (a : Fin nA) (s' : Fin nS) : ℕ :=
  (D.filter (fun t => t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s')).length

noncomputable def empBehavior {nS nA : ℕ}
    (D : List (Fin nS × Fin nA × ℝ × Fin nS)) (s : Fin nS) (a : Fin nA) : ℝ :=
  (saCount D s a : ℝ) / (sCount D s : ℝ)

noncomputable def empReward {nS nA : ℕ}
    (D : List (Fin nS × Fin nA × ℝ × Fin nS)) (s : Fin nS) (a : Fin nA) : ℝ :=
  ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).map (fun t => t.2.2.1)).sum / (saCount D s a : ℝ)

noncomputable def empTransitions {nS nA : ℕ}
    (D : List (Fin nS × Fin nA × ℝ × Fin nS)) (s : Fin nS) (a : Fin nA) (s' : Fin nS) : ℝ :=
  (sasCount D s a s' : ℝ) / (saCount D s a : ℝ)

noncomputable def policyMatrix {nS nA : ℕ}
    (T : Fin nS → Fin nA → Fin nS → ℝ) (π : Fin nS → Fin nA → ℝ) :
    Matrix (Fin nS) (Fin nS) ℝ :=
  fun s s' => ∑ a : Fin nA, π s a * T s a s'

noncomputable def discountedStateDist {nS nA : ℕ}
    (T : Fin nS → Fin nA → Fin nS → ℝ) (γ : ℝ) (ρ : Fin nS → ℝ)
    (π : Fin nS → Fin nA → ℝ) : Fin nS → ℝ :=
  fun s' => (1 - γ) * ∑ s : Fin nS, ρ s * ((1 : Matrix (Fin nS) (Fin nS) ℝ) - γ • policyMatrix T π)⁻¹ s s'

noncomputable def mdpReturn {nS nA : ℕ}
    (T : Fin nS → Fin nA → Fin nS → ℝ) (r : Fin nS → Fin nA → ℝ) (γ : ℝ) (ρ : Fin nS → ℝ)
    (π : Fin nS → Fin nA → ℝ) : ℝ :=
  (1 / (1 - γ)) * ∑ s : Fin nS, ∑ a : Fin nA, discountedStateDist T γ ρ π s * π s a * r s a

noncomputable def cqlDivergence {nS nA : ℕ}
    (π : Fin nS → Fin nA → ℝ) (β : Fin nS → Fin nA → ℝ) (s : Fin nS) : ℝ :=
  ∑ a : Fin nA, π s a * (π s a / β s a - 1)

noncomputable def cqlPenalizedReturn {nS nA : ℕ}
    (T : Fin nS → Fin nA → Fin nS → ℝ) (r : Fin nS → Fin nA → ℝ) (γ : ℝ) (ρ : Fin nS → ℝ)
    (β : Fin nS → Fin nA → ℝ) (α : ℝ) (π : Fin nS → Fin nA → ℝ) : ℝ :=
  mdpReturn T r γ ρ π -
    α * (1 / (1 - γ)) *
      ∑ s : Fin nS, discountedStateDist T γ ρ π s * cqlDivergence π β s

def IsPolicy {nS nA : ℕ} (π : Fin nS → Fin nA → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a : Fin nA, π s a = 1)

def IsInitDist {nS : ℕ} (ρ : Fin nS → ℝ) : Prop :=
  (∀ s, 0 ≤ ρ s) ∧ (∑ s : Fin nS, ρ s = 1)

def IsTransitionKernel {nS nA : ℕ} (T : Fin nS → Fin nA → Fin nS → ℝ) : Prop :=
  (∀ s a s', 0 ≤ T s a s') ∧ (∀ s a, ∑ s' : Fin nS, T s a s' = 1)

noncomputable def claim_1 : Prop :=
  ∀ (nS nA : ℕ) (D : List (Fin nS × Fin nA × ℝ × Fin nS))
    (T : Fin nS → Fin nA → Fin nS → ℝ) (r : Fin nS → Fin nA → ℝ)
    (γ Rmax α δ Cr CT : ℝ) (ρ : Fin nS → ℝ) (πstar : Fin nS → Fin nA → ℝ),
    0 < γ → γ < 1 →
    0 < δ → δ < 1 →
    0 ≤ Rmax →
    0 ≤ α →
    0 ≤ Cr → 0 ≤ CT →
    IsTransitionKernel T →
    (∀ s a, |r s a| ≤ Rmax) →
    IsInitDist ρ →
    IsPolicy πstar →
    (∀ s, 0 < sCount D s) →
    (∀ s a, 0 < empBehavior D s a) →
    (∀ s a, 0 < saCount D s a →
      |empReward D s a - r s a| ≤ Cr / Real.sqrt (saCount D s a : ℝ)) →
    (∀ s a, 0 < saCount D s a →
      ∑ s' : Fin nS, |empTransitions D s a s' - T s a s'| ≤
        CT / Real.sqrt (saCount D s a : ℝ)) →
    (∀ π : Fin nS → Fin nA → ℝ, IsPolicy π →
      cqlPenalizedReturn (empTransitions D) (empReward D) γ ρ (empBehavior D) α π ≤
        cqlPenalizedReturn (empTransitions D) (empReward D) γ ρ (empBehavior D) α πstar) →
    mdpReturn T r γ ρ πstar ≥
      mdpReturn T r γ ρ (empBehavior D) -
        2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
          ∑ s : Fin nS, discountedStateDist (empTransitions D) γ ρ πstar s *
            (Real.sqrt (nA : ℝ) / Real.sqrt (sCount D s : ℝ) *
              Real.sqrt (cqlDivergence πstar (empBehavior D) s + 1)) +
        α * (1 / (1 - γ)) *
          ∑ s : Fin nS, discountedStateDist (empTransitions D) γ ρ πstar s *
            cqlDivergence πstar (empBehavior D) s

end Audit.A3829s7
