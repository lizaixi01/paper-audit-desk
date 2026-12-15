import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s2

noncomputable def psiTilde (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (⨅ α : {α : ℝ // α * t ≤ 0}, ((1 + t) / 2) * φ α.val + (1 - (1 + t) / 2) * φ (-α.val))
    - ⨅ α : ℝ, ((1 + t) / 2) * φ α + (1 - (1 + t) / 2) * φ (-α)

noncomputable def psiFun (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ v : ℝ, t * v - ⨆ u ∈ Set.Icc (0 : ℝ) 1, u * v - psiTilde φ u

noncomputable def psiInv (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Set.Icc 0 1 ∧ s ≤ psiFun φ t}

def claim_1 : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (hε : 0 ≤ ε) (φ : ℝ → ℝ),
    (∀ t : ℝ, 0 ≤ φ t) →
    1 ≤ φ 0 →
    (∀ η : ℝ, η ∈ Set.Icc 0 1 → η ≠ 1 / 2 →
      (⨅ α : {α : ℝ // α * (2 * η - 1) ≤ 0}, η * φ α.val + (1 - η) * φ (-α.val))
        > ⨅ α : ℝ, η * φ α + (1 - η) * φ (-α)) →
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f →
    ∀ (D : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ)),
      MeasureTheory.IsProbabilityMeasure D →
      D {z : EuclideanSpace ℝ (Fin d) × ℝ | z.1 ∉ X ∨ ¬ (z.2 = 1 ∨ z.2 = -1)} = 0 →
      ∀ lam : ℝ, 0 < lam →
        let Rnat : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ :=
          fun g => (D {z : EuclideanSpace ℝ (Fin d) × ℝ | g z.1 * z.2 ≤ 0}).toReal
        let Radv : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ :=
          fun g => (D {z : EuclideanSpace ℝ (Fin d) × ℝ |
            ∃ x' ∈ X, ‖x' - z.1‖ ≤ ε ∧ g x' * z.2 ≤ 0}).toReal
        let Rphi : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ :=
          fun g => ∫ z, φ (g z.1 * z.2) ∂D
        let RnatStar : ℝ := ⨅ g : EuclideanSpace ℝ (Fin d) → ℝ, ⨅ _ : Measurable g, Rnat g
        let RphiStar : ℝ := ⨅ g : EuclideanSpace ℝ (Fin d) → ℝ, ⨅ _ : Measurable g, Rphi g
        let bdyProb : ℝ :=
          (D {z : EuclideanSpace ℝ (Fin d) × ℝ |
            z.1 ∈ X ∧ (∃ x' ∈ X, ‖x' - z.1‖ ≤ ε ∧ f z.1 * f x' ≤ 0)
              ∧ f z.1 * z.2 > 0}).toReal
        let bdySur : ℝ :=
          ∫ z, ⨆ x' ∈ {x' : EuclideanSpace ℝ (Fin d) | x' ∈ X ∧ ‖x' - z.1‖ ≤ ε},
            φ (f x' * f z.1 / lam) ∂D
        Radv f - RnatStar ≤ psiInv φ (Rphi f - RphiStar) + bdyProb ∧
        psiInv φ (Rphi f - RphiStar) + bdyProb ≤ psiInv φ (Rphi f - RphiStar) + bdySur

end Audit.A3471s2
