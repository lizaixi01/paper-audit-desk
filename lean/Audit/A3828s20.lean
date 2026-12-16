import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s20

open scoped BigOperators

noncomputable def trialCount {N : ℕ} (f : Fin N → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => f i = true)).card

noncomputable def uniformTrialProbability {N : ℕ} (event : (Fin N → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter event).card : ℝ) /
    (Fintype.card (Fin N → Bool) : ℝ)

def claim_1 : Prop :=
  ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ω Δ' δ : ℝ) (hδ : 0 < δ),
    uniformTrialProbability (N := m * n)
      (fun r =>
        |((trialCount r : ℝ) - (ω + Δ') * (m * n : ℕ))| <
          δ * (m * n : ℕ)) <
      2 * Real.exp (-2 * δ ^ 2 * (m * n : ℕ))

end Audit.A3828s20
