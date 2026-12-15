import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s2

noncomputable def entropy {Ω : Type*} [Fintype Ω] (μ : PMF Ω) : ℝ :=
  -∑ o : Ω, (μ o).toReal * Real.log (μ o).toReal

noncomputable def mutualInformation {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropy (μ.map X) + entropy (μ.map Y) -
    entropy (μ.map fun o => (X o, Y o))

def claim_1 : Prop :=
  ∀ (Ω α β : Type*) [Fintype Ω] [Fintype α] [Fintype β]
    (μ : PMF Ω) (X : ℕ → Ω → α) (Y : ℕ → Ω → β)
    (Hminus Hplus : ℕ) (a : ℕ),
    Hminus ≤ Hplus →
    ∃ H : ℕ, Hminus ≤ H ∧ H ≤ Hplus ∧ a ∣ H ∧
      mutualInformation μ (X H) (Y H) ≤
        (H : ℝ) / (Real.log H * Real.log (Real.log (Real.log H)))

end Audit.A3478s2
