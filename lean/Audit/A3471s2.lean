import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s2

noncomputable def paperConj (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup (Set.range fun u => u * v - g u)

noncomputable def paperC (φ : ℝ → ℝ) (η α : ℝ) : ℝ :=
  η * φ α + (1 - η) * φ (-α)

noncomputable def paperH (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  sInf (Set.range fun α => paperC φ η α)

noncomputable def paperHminus (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  sInf {a | ∃ α : ℝ, α * (2 * η - 1) ≤ 0 ∧ a = paperC φ η α}

noncomputable def paperTilde (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  paperHminus φ ((1 + θ) / 2) - paperH φ ((1 + θ) / 2)

noncomputable def paperPsi (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  paperConj (paperConj (paperTilde φ)) θ

noncomputable def paperPsiInv (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Function.invFun (paperPsi φ) t

noncomputable def paperLabel (b : Bool) : ℝ := if b then 1 else -1

noncomputable def paperBall {E : Type} [NormedAddCommGroup E] (S : Set E)
    (ε : ℝ) (x : ↥S) : Set ↥S :=
  {x' | ‖x'.1 - x.1‖ ≤ ε}

noncomputable def paperNaturalRisk {E : Type} [MeasurableSpace E] (S : Set E)
    (μ : MeasureTheory.Measure (↥S × Bool)) (f : ↥S → ℝ) : ℝ :=
  (μ {z : ↥S × Bool | f z.1 * paperLabel z.2 ≤ 0}).toReal

noncomputable def paperRobustRisk {E : Type} [NormedAddCommGroup E]
    [MeasurableSpace E] (S : Set E) (ε : ℝ)
    (μ : MeasureTheory.Measure (↥S × Bool)) (f : ↥S → ℝ) : ℝ :=
  (μ {z : ↥S × Bool |
      ∃ x' ∈ paperBall S ε z.1, f x' * paperLabel z.2 ≤ 0}).toReal

noncomputable def paperSurrogateRisk {E : Type} [MeasurableSpace E] (S : Set E)
    (φ : ℝ → ℝ) (μ : MeasureTheory.Measure (↥S × Bool)) (f : ↥S → ℝ) : ℝ :=
  MeasureTheory.integral μ fun z : ↥S × Bool => φ (f z.1 * paperLabel z.2)

noncomputable def paperMeasurableScores {E : Type} [MeasurableSpace E]
    (S : Set E) : Type :=
  {f : ↥S → ℝ // Measurable f}

noncomputable def paperNaturalStar {E : Type} [MeasurableSpace E] (S : Set E)
    (μ : MeasureTheory.Measure (↥S × Bool)) : ℝ :=
  sInf (Set.range fun f : paperMeasurableScores S => paperNaturalRisk S μ f.1)

noncomputable def paperSurrogateStar {E : Type} [MeasurableSpace E] (S : Set E)
    (φ : ℝ → ℝ) (μ : MeasureTheory.Measure (↥S × Bool)) : ℝ :=
  sInf (Set.range fun f : paperMeasurableScores S => paperSurrogateRisk S φ μ f.1)

noncomputable def paperBoundaryProbability {E : Type} [NormedAddCommGroup E]
    [MeasurableSpace E] (S : Set E) (ε : ℝ)
    (μ : MeasureTheory.Measure (↥S × Bool)) (f : ↥S → ℝ) : ℝ :=
  (μ {z : ↥S × Bool |
      (∃ x' ∈ paperBall S ε z.1, f z.1 * f x' ≤ 0) ∧
        f z.1 * paperLabel z.2 > 0}).toReal

noncomputable def paperInnerMax {E : Type} [NormedAddCommGroup E] (S : Set E)
    (φ : ℝ → ℝ) (lam ε : ℝ) (f : ↥S → ℝ) (x : ↥S) : ℝ :=
  sSup ((fun x' => φ (f x' * f x / lam)) '' paperBall S ε x)

noncomputable def paperRegularizationExpectation {E : Type}
    [NormedAddCommGroup E] [MeasurableSpace E] (S : Set E)
    (φ : ℝ → ℝ) (lam ε : ℝ)
    (μ : MeasureTheory.Measure (↥S × Bool)) (f : ↥S → ℝ) : ℝ :=
  MeasureTheory.integral μ
    fun z : ↥S × Bool => paperInnerMax S φ lam ε f z.1

noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (_ : Module.finrank ℝ E = d) (S : Set E) (φ : ℝ → ℝ),
    (∀ a : ℝ, 0 ≤ φ a) →
    1 ≤ φ 0 →
    (∀ η : ℝ, η ∈ Set.Icc (0 : ℝ) 1 → η ≠ 1 / 2 →
      paperHminus φ η > paperH φ η) →
    ∀ (f : ↥S → ℝ), Measurable f →
    ∀ (μ : MeasureTheory.Measure (↥S × Bool)),
      MeasureTheory.IsProbabilityMeasure μ →
    ∀ (ε lam : ℝ), 0 < lam →
    paperRobustRisk S ε μ f - paperNaturalStar S μ ≤
      paperPsiInv φ (paperSurrogateRisk S φ μ f - paperSurrogateStar S φ μ) +
        paperBoundaryProbability S ε μ f ∧
    paperPsiInv φ (paperSurrogateRisk S φ μ f - paperSurrogateStar S φ μ) +
      paperBoundaryProbability S ε μ f ≤
    paperPsiInv φ (paperSurrogateRisk S φ μ f - paperSurrogateStar S φ μ) +
      paperRegularizationExpectation S φ lam ε μ f

end Audit.A3471s2
