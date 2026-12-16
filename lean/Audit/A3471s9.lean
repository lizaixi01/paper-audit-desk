import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s9

noncomputable def twoLabels : Set ℝ := {-1, 1}

noncomputable def ind01 (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable p) 1 0

noncomputable def genericBall {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x' | x' ∈ X ∧ nrm (x' - x) ≤ ε}

noncomputable def ell2Ball {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x' | x' ∈ X ∧ ‖x - x'‖ ≤ ε}

noncomputable def classifierFamily (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ‖w‖ = 1}

noncomputable def robustRisk {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (D : MeasureTheory.Measure (↥X × ↥twoLabels)) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p, ind01 (∃ x' ∈ ell2Ball X (p.1 : EuclideanSpace ℝ (Fin d)) ε,
      (p.2 : ℝ) * inner ℝ w x' ≤ 0) ∂D

noncomputable def empiricalMarginTerm {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (n : ℕ)
    (s : Fin n → (↥X × ↥twoLabels)) (γ : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    ind01 (∃ x' ∈ genericBall X nrm ((s i).1 : EuclideanSpace ℝ (Fin d)) ε,
      ((s i).2 : ℝ) * inner ℝ w x' ≤ 2 * γ)

noncomputable def sampleMeasure {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ)
    (D : MeasureTheory.Measure (↥X × ↥twoLabels)) :
    MeasureTheory.Measure (Fin n → (↥X × ↥twoLabels)) :=
  MeasureTheory.Measure.pi (fun _ => D)

noncomputable def goodEvent {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ) (b ε : ℝ) (n : ℕ) (δ : ℝ)
    (D : MeasureTheory.Measure (↥X × ↥twoLabels)) (C : ℝ) :
    Set (Fin n → (↥X × ↥twoLabels)) :=
  {s | ∀ γ : ℝ, 0 < γ → ∀ w ∈ classifierFamily d,
      robustRisk X ε D w ≤
        empiricalMarginTerm X nrm ε n s γ w +
          Real.sqrt ((C / (n : ℝ)) *
            (b ^ 2 / γ ^ 2 * Real.log (n : ℝ) + Real.log (1 / δ)))}

noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d)))
      (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
      (_h1 : ∀ x, 0 ≤ nrm x)
      (_h2 : ∀ x y, nrm (x + y) ≤ nrm x + nrm y)
      (_h3 : ∀ (a : ℝ) (x), nrm (a • x) = |a| * nrm x)
      (_h4 : ∀ x, nrm x = 0 ↔ x = 0)
      (b ε : ℝ) (_hb : 0 ≤ b) (_hε : 0 < ε)
      (_hdata : ∀ x : ↥X, ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ b)
      (n : ℕ) (_hn : 0 < n) (δ : ℝ) (_hδ : 0 < δ) (_hδ' : δ < 1)
      (D : MeasureTheory.Measure (↥X × ↥twoLabels)) [MeasureTheory.IsProbabilityMeasure D],
      (1 - δ : ℝ) ≤
        ((sampleMeasure X n D) (goodEvent X nrm b ε n δ D C)).toReal

end Audit.A3471s9
