import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s5

noncomputable def dotp {k : ℕ} (a b : Fin k → ℝ) : ℝ := ∑ i, a i * b i

noncomputable def zstarP {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf ((fun w => dotp c w) '' S)

noncomputable def WstarP {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ ∀ v ∈ S, dotp c w ≤ dotp c v}

noncomputable def suppP {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sSup ((fun w => dotp c w) '' S)

noncomputable def ellSPO {d : ℕ} (S : Set (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  sSup ((fun w => dotp c w) '' WstarP S chat) - zstarP S c

noncomputable def ellSPOplus {d : ℕ} (S : Set (Fin d → ℝ))
    (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  suppP S (c - 2 • chat) + 2 * dotp chat (wstar c) - zstarP S c

noncomputable def condDistP {p d : ℕ}
    (D : MeasureTheory.Measure ((Fin p → ℝ) × (Fin d → ℝ)))
    [MeasureTheory.IsFiniteMeasure D] (x : Fin p → ℝ) :
    MeasureTheory.Measure (Fin d → ℝ) :=
  D.condKernel x

noncomputable def cbarP {p d : ℕ}
    (D : MeasureTheory.Measure ((Fin p → ℝ) × (Fin d → ℝ)))
    [MeasureTheory.IsFiniteMeasure D] (x : Fin p → ℝ) :
    Fin d → ℝ :=
  ∫ c, c ∂(condDistP D x)

noncomputable def riskSPO {p d : ℕ}
    (D : MeasureTheory.Measure ((Fin p → ℝ) × (Fin d → ℝ)))
    (S : Set (Fin d → ℝ)) (f : (Fin p → ℝ) → (Fin d → ℝ)) : ℝ :=
  ∫ xc, ellSPO S (f xc.1) xc.2 ∂D

noncomputable def riskSPOplus {p d : ℕ}
    (D : MeasureTheory.Measure ((Fin p → ℝ) × (Fin d → ℝ)))
    (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (f : (Fin p → ℝ) → (Fin d → ℝ)) : ℝ :=
  ∫ xc, ellSPOplus S wstar (f xc.1) xc.2 ∂D

def claim_1 : Prop :=
  ∀ (p d : ℕ) (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (D : MeasureTheory.Measure ((Fin p → ℝ) × (Fin d → ℝ))),
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ c, wstar c ∈ WstarP S c) →
    ∀ [MeasureTheory.IsProbabilityMeasure D],
    MeasureTheory.Integrable Prod.snd D →
    (∀ᵐ xc ∂D, xc.1 ∈ X) →
    (∀ᵐ x ∂(D.map Prod.fst), (WstarP S (cbarP D x)).ncard = 1) →
    (∀ x ∈ X, (condDistP D x).map (fun c => 2 • cbarP D x - c) = condDistP D x) →
    (∀ x ∈ X, MeasureTheory.Measure.AbsolutelyContinuous (condDistP D x)
      MeasureTheory.volume) →
    interior S ≠ ∅ →
    ∀ f : (Fin p → ℝ) → (Fin d → ℝ), Measurable f →
      MeasureTheory.Integrable (fun xc => ellSPOplus S wstar (f xc.1) xc.2) D →
      (∀ g : (Fin p → ℝ) → (Fin d → ℝ), Measurable g →
        MeasureTheory.Integrable (fun xc => ellSPOplus S wstar (g xc.1) xc.2) D →
        riskSPOplus D S wstar f ≤ riskSPOplus D S wstar g) →
      (∀ᵐ x ∂(D.map Prod.fst), f x = cbarP D x) ∧
      MeasureTheory.Integrable (fun xc => ellSPO S (f xc.1) xc.2) D ∧
      (∀ g : (Fin p → ℝ) → (Fin d → ℝ), Measurable g →
        MeasureTheory.Integrable (fun xc => ellSPO S (g xc.1) xc.2) D →
        riskSPO D S f ≤ riskSPO D S g)

end Audit.A3540s5
