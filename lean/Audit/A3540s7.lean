import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s7

open MeasureTheory Set

noncomputable def supportFn (d : ℕ) (S : Set (Fin d → ℝ)) : (Fin d → ℝ) → ℝ :=
  fun y => sSup ((fun w => ∑ i, y i * w i) '' S)

noncomputable def zStar (d : ℕ) (S : Set (Fin d → ℝ)) : (Fin d → ℝ) → ℝ :=
  fun y => sInf ((fun w => ∑ i, y i * w i) '' S)

noncomputable def spoPlusLoss (d : ℕ) (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (chat c : Fin d → ℝ) : ℝ :=
  supportFn d S (c - 2 • chat) + 2 * (∑ i, chat i * wstar c i) - zStar d S c

noncomputable def spoPlusRisk (d : ℕ) (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (chat : Fin d → ℝ) : ℝ :=
  ∫ c, spoPlusLoss d S wstar chat c ∂μ

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ)) (μ : Measure (Fin d → ℝ))
    (wstar : (Fin d → ℝ) → (Fin d → ℝ)),
  S.Nonempty →
  IsCompact S →
  Convex ℝ S →
  (∀ y, wstar y ∈ S ∧ zStar d S y = ∑ i, y i * wstar y i) →
  μ Set.univ = 1 →
  μ.AbsolutelyContinuous volume →
  Integrable (fun c => c) μ →
  MeasureTheory.Measure.map (fun c => 2 • (∫ x, x ∂μ) - c) μ = μ →
  (∀ chat : Fin d → ℝ, spoPlusRisk d S wstar μ (∫ x, x ∂μ) ≤ spoPlusRisk d S wstar μ chat) ∧
  ((interior S).Nonempty →
    ∀ chat : Fin d → ℝ, spoPlusRisk d S wstar μ chat ≤ spoPlusRisk d S wstar μ (∫ x, x ∂μ) →
      chat = ∫ x, x ∂μ)

end Audit.A3540s7
