import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s2

noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (E S : Set Ω) : ℝ :=
  ((μ (E ∩ S)) / (μ S)).toReal

noncomputable def gamma {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A Y f : Ω → Bool) (a : Bool) : ℝ × ℝ :=
  ((condProb μ {ω | f ω = true} {ω | A ω = a ∧ Y ω = false}),
   (condProb μ {ω | f ω = true} {ω | A ω = a ∧ Y ω = true}))

noncomputable def Ppoly {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A Y f : Ω → Bool) (a : Bool) : Set (ℝ × ℝ) :=
  (convexHull ℝ) {(0, 0), (1, 1), gamma μ A Y f a, gamma μ A Y (fun ω => !f ω) a}

noncomputable def derivedFrom {Ω : Type*} [MeasurableSpace Ω] {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure Ω) (X : Ω → α) (A R Ytil : Ω → Bool) : Prop :=
  ∀ (E : Set α), MeasurableSet E → ∀ (b r a : Bool),
    condProb μ {ω | Ytil ω = b ∧ X ω ∈ E} {ω | R ω = r ∧ A ω = a}
      = condProb μ {ω | Ytil ω = b} {ω | R ω = r ∧ A ω = a}
        * condProb μ {ω | X ω ∈ E} {ω | R ω = r ∧ A ω = a}

def claim_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {α : Type*} [MeasurableSpace α]
    (X : Ω → α) (A Y Yhat Ytil : Ω → Bool),
    derivedFrom μ X A Yhat Ytil ↔ ∀ a : Bool, gamma μ A Y Ytil a ∈ Ppoly μ A Y Yhat a

end Audit.A3504s2
