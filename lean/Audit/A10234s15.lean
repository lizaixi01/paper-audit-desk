import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s15

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def charFun {d : ℕ} (μ : MeasureTheory.Measure (E d))
    (r : E d) : ℂ :=
  ∫ x, Complex.exp (Complex.I * ((inner ℝ r x : ℝ) : ℂ)) ∂μ

noncomputable def charJoint {p q : ℕ}
    (ξ : MeasureTheory.Measure (E p × E q)) (t : E p) (s : E q) : ℂ :=
  ∫ z, Complex.exp
    (Complex.I * (((inner ℝ t z.1 + inner ℝ s z.2 : ℝ) : ℂ))) ∂ξ

noncomputable def marginalX {p q : ℕ}
    (ξ : MeasureTheory.Measure (E p × E q)) : MeasureTheory.Measure (E p) :=
  ξ.map (fun z => z.1)

noncomputable def marginalY {p q : ℕ}
    (ξ : MeasureTheory.Measure (E p × E q)) : MeasureTheory.Measure (E q) :=
  ξ.map (fun z => z.2)

noncomputable def characteristicDifference {p q : ℕ}
    (ξ : MeasureTheory.Measure (E p × E q)) (u : E p × E q) : ℂ :=
  charJoint ξ u.1 u.2 -
    charFun (marginalX ξ) u.1 * charFun (marginalY ξ) u.2

noncomputable def weightedNormSq {p q : ℕ}
    (γ : E p × E q → ℂ) (w : E p × E q → ℝ) : ℝ :=
  ∫ u, w u * Complex.normSq (γ u) ∂MeasureTheory.volume

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (ξ : MeasureTheory.Measure (E p × E q)),
      ξ Set.univ = 1 →
      ∀ (w : E p × E q → ℝ),
        (∀ u, 0 < w u) →
        MeasureTheory.Integrable
          (fun u => w u * Complex.normSq (characteristicDifference ξ u))
          MeasureTheory.volume →
        (weightedNormSq (characteristicDifference ξ) w = 0 ↔
          ξ = (marginalX ξ).prod (marginalY ξ))

end Audit.A10234s15
