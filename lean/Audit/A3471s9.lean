import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s9

open MeasureTheory Real

noncomputable def Ball2 (d : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := {x' | ‖x' - x‖ ≤ ε}

noncomputable def dotp (d : ℕ) (w x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i, w i * x i

noncomputable def robSet (d : ℕ) (ε : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | ∃ x', x' ∈ Ball2 d ε p.1 ∧ p.2 * dotp d w x' ≤ 0}

open Classical in
noncomputable def empTerm (d : ℕ) (ε : ℝ) (n : ℕ) (w : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i,
    if ∃ x', x' ∈ Ball2 d ε (s i).1 ∧ (s i).2 * dotp d w x' ≤ 2 * γ then 1 else 0

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (b : ℝ), 0 < b →
      ∀ ε : ℝ, 0 ≤ ε →
        ∀ (D : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure D],
          (∀ᵐ p ∂D, ‖p.1‖ ≤ b) →
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              ∀ n : ℕ, 1 ≤ n →
                ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin n => D)
                  {s | ∀ γ : ℝ, 0 < γ →
                    ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
                      D (robSet d ε w) ≤
                        ENNReal.ofReal (empTerm d ε n w γ s +
                          Real.sqrt (C / (n : ℝ) *
                            (b ^ 2 / γ ^ 2 * Real.log (n : ℝ) + Real.log (1 / δ))))}

end Audit.A3471s9
