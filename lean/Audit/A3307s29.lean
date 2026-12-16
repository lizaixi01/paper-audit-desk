import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s29

def claim_1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    (T : X → X) (_hmT : Measurable T)
    (_hpreserve : ∀ s : Set X, MeasurableSet s → μ (T ⁻¹' s) = μ s)
    (a b : ℝ) (hab : a ≤ b)
    (S : Submodule ℝ (MeasureTheory.Lp ℝ 2 μ))
    (_hSclosed : IsClosed (S : Set (MeasureTheory.Lp ℝ 2 μ)))
    (_hSconst : ∀ c : ℝ, ∃ f : MeasureTheory.Lp ℝ 2 μ, f ∈ S ∧ (∀ᵐ x ∂μ, f x = c))
    (_hSabs : ∀ f : MeasureTheory.Lp ℝ 2 μ, f ∈ S →
      ∃ g : MeasureTheory.Lp ℝ 2 μ, g ∈ S ∧ (∀ᵐ x ∂μ, g x = |f x|))
    (_hSmin : ∀ f g : MeasureTheory.Lp ℝ 2 μ, f ∈ S → g ∈ S →
      ∃ h : MeasureTheory.Lp ℝ 2 μ, h ∈ S ∧ (∀ᵐ x ∂μ, h x = min (f x) (g x)))
    (_hSmax : ∀ f g : MeasureTheory.Lp ℝ 2 μ, f ∈ S → g ∈ S →
      ∃ h : MeasureTheory.Lp ℝ 2 μ, h ∈ S ∧ (∀ᵐ x ∂μ, h x = max (f x) (g x)))
    (φ : X → ℝ) (hφ : MeasureTheory.MemLp φ 2 μ)
    (hbound : ∀ᵐ x ∂μ, a ≤ φ x ∧ φ x ≤ b)
    (φcomp : MeasureTheory.Lp ℝ 2 μ)
    (hφcompS : φcomp ∈ S)
    (_hclosest : ∀ g : MeasureTheory.Lp ℝ 2 μ, g ∈ S →
      ‖MeasureTheory.MemLp.toLp φ hφ - φcomp‖ ≤ ‖MeasureTheory.MemLp.toLp φ hφ - g‖),
    (∀ᵐ x ∂μ, a ≤ φcomp x ∧ φcomp x ≤ b)

end Audit.A3307s29
