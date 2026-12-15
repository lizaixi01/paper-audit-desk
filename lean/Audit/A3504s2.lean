import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s2

open MeasureTheory Set

noncomputable def cprob {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (E F : Set Ω) : ℝ :=
  (μ E).toReal / (μ F).toReal

noncomputable def gamma {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Z A Y : Ω → Bool) (a : Bool) : ℝ × ℝ :=
  ( cprob μ {ω | Z ω = true ∧ A ω = a ∧ Y ω = false} {ω | A ω = a ∧ Y ω = false},
    cprob μ {ω | Z ω = true ∧ A ω = a ∧ Y ω = true} {ω | A ω = a ∧ Y ω = true} )

noncomputable def poly {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Z A Y : Ω → Bool) (a : Bool) : Set (ℝ × ℝ) :=
  convexHull ℝ {p | p = (0, 0) ∨ p = gamma μ Z A Y a
                     ∨ p = gamma μ (fun ω => Bool.not (Z ω)) A Y a
                     ∨ p = (1, 1)}

noncomputable def derived {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (α : Type) [MeasurableSpace α]
    (X : Ω → α) (Yt R A : Ω → Bool) : Prop :=
  ∀ S : Set α, MeasurableSet S → ∀ b r a : Bool,
    (μ {ω | Yt ω = b ∧ X ω ∈ S ∧ R ω = r ∧ A ω = a}).toReal
      * (μ {ω | R ω = r ∧ A ω = a}).toReal
    = (μ {ω | Yt ω = b ∧ R ω = r ∧ A ω = a}).toReal
      * (μ {ω | X ω ∈ S ∧ R ω = r ∧ A ω = a}).toReal

noncomputable def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : Type) [MeasurableSpace α] (X : Ω → α) (A Y Yh Yt : Ω → Bool),
    derived μ α X Yt Yh A ↔ ∀ a : Bool, gamma μ Yt A Y a ∈ poly μ Yh A Y a

end Audit.A3504s2
