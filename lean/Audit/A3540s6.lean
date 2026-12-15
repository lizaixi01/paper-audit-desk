import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s6

noncomputable def optimalSet {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ ∀ v ∈ S, dotProduct c w ≤ dotProduct c v}

noncomputable def optimalValue {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf (Set.image (fun w => dotProduct c w) S)

noncomputable def unambiguousLoss {d : ℕ} (S : Set (Fin d → ℝ))
    (chat c : Fin d → ℝ) : ℝ :=
  sSup (Set.image (fun w => dotProduct c w) (optimalSet S chat)) -
    optimalValue S c

noncomputable def spoRisk {d : ℕ} (S : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (chat : Fin d → ℝ) : ℝ :=
  MeasureTheory.integral μ (fun c => unambiguousLoss S chat c)

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ)) (μ : MeasureTheory.Measure (Fin d → ℝ)),
    S.Nonempty →
    IsCompact S →
    Convex ℝ S →
    MeasureTheory.IsProbabilityMeasure μ →
    MeasureTheory.Integrable (fun c : Fin d → ℝ => c) μ →
    ∀ cstar : Fin d → ℝ,
      spoRisk S μ cstar = ⨅ chat : Fin d → ℝ, spoRisk S μ chat →
      optimalSet S cstar ⊆ optimalSet S (MeasureTheory.integral μ (fun c : Fin d → ℝ => c)) ∧
      ((optimalSet S cstar).Subsingleton →
        optimalSet S cstar ⊆ optimalSet S (MeasureTheory.integral μ (fun c : Fin d → ℝ => c)) →
        spoRisk S μ cstar = ⨅ chat : Fin d → ℝ, spoRisk S μ chat)

end Audit.A3540s6
