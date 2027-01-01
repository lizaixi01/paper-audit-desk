import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10881s5

universe u

structure Mechanism (D : Type u) (R : Type u) [MeasurableSpace R] where
  prob : D → MeasureTheory.Measure R
  isProb : ∀ d : D, MeasureTheory.IsProbabilityMeasure (prob d)

def IsDP {D R : Type u} [MeasurableSpace R]
    (adj : D → D → Prop) (eps : ℝ) (f : Mechanism D R) : Prop :=
  ∀ d d' : D, adj d d' → ∀ S : Set R,
    f.prob d S ≤ ENNReal.ofReal (Real.exp eps) * f.prob d' S

def IsAdaptiveComposition {D R : Type u} [MeasurableSpace R]
    (adj : D → D → Prop) (eps : ℝ) :
    ℕ → Mechanism D R → Prop
  | 0, f => ∀ d₁ d₂ : D, f.prob d₁ = f.prob d₂
  | n + 1, f =>
      ∃ (A : Type u) (mA : MeasurableSpace A),
        ∃ (g : @Mechanism D A mA),
          @IsDP D A mA adj eps g ∧
          ∃ (h : A → Mechanism D R),
            (∀ a : A, IsAdaptiveComposition adj eps n (h a)) ∧
            (∀ d : D,
              f.prob d =
                MeasureTheory.Measure.bind (g.prob d)
                  (fun a : A => (h a).prob d))

def claim_1 : Prop :=
  ∀ {D R : Type u} [MeasurableSpace R]
    (adj : D → D → Prop) (eps : ℝ) (n : ℕ)
    (f : Mechanism D R),
    IsAdaptiveComposition adj eps n f →
    ∀ d d' : D,
      adj d d' →
      ∀ S : Set R,
        f.prob d S ≤
          ENNReal.ofReal
            (Real.exp
              (2 * eps *
                Real.sqrt
                  ((n : ℝ) * Real.log (1 / (f.prob d' S).toReal))))
            * f.prob d' S

end Audit.A10881s5
