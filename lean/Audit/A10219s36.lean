import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s36

noncomputable def nuclearNorm {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  let hH : (X.transpose * X).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  ∑ k : Fin n2, Real.sqrt (hH.eigenvalues k)

open Classical in
noncomputable def jointLowRankUniqueProb {n1 n2 r : ℕ} (m : ℕ)
    (hr1 : r ≤ n1) (hr2 : r ≤ n2) (sigma : Fin r → ℝ)
    (Ωprob : Type) [MeasureTheory.MeasureSpace Ωprob]
    (Q1 : Ωprob → Matrix.orthogonalGroup (Fin n1) ℝ)
    (Q2 : Ωprob → Matrix.orthogonalGroup (Fin n2) ℝ) : ℝ :=
  let allOm := Finset.powersetCard m (Finset.univ : Finset (Fin n1 × Fin n2))
  ENNReal.toReal <| ∫⁻ ω : Ωprob,
    let M : Matrix (Fin n1) (Fin n2) ℝ :=
      ∑ k : Fin r, sigma k • Matrix.of (fun i j =>
        (Q1 ω).1 i ⟨k, lt_of_lt_of_le k.isLt hr1⟩ *
        (Q2 ω).1 j ⟨k, lt_of_lt_of_le k.isLt hr2⟩)
    let good := allOm.filter (fun Om =>
      (∀ X : Matrix (Fin n1) (Fin n2) ℝ,
        (∀ p ∈ Om, X p.1 p.2 = M p.1 p.2) → X.rank ≤ r → X = M) ∧
      (∀ X : Matrix (Fin n1) (Fin n2) ℝ,
        (∀ p ∈ Om, X p.1 p.2 = M p.1 p.2) → nuclearNorm X ≤ nuclearNorm M → X = M))
    ENNReal.ofReal ((good.card : ℝ) / (allOm.card : ℝ))

def claim_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n1 n2 r m : ℕ) (hr1 : r ≤ n1) (hr2 : r ≤ n2)
      (sigma : Fin r → ℝ)
      (μ1 : MeasureTheory.Measure (Matrix.orthogonalGroup (Fin n1) ℝ))
      (μ2 : MeasureTheory.Measure (Matrix.orthogonalGroup (Fin n2) ℝ))
      (Ωprob : Type) [MeasureTheory.MeasureSpace Ωprob]
      (Q1 : Ωprob → Matrix.orthogonalGroup (Fin n1) ℝ)
      (Q2 : Ωprob → Matrix.orthogonalGroup (Fin n2) ℝ),
      1 ≤ n1 → 1 ≤ n2 → m ≤ n1 * n2 →
      (∀ k, 0 < sigma k) →
      MeasureTheory.IsProbabilityMeasure μ1 → μ1.IsMulLeftInvariant →
      MeasureTheory.IsProbabilityMeasure μ2 → μ2.IsMulLeftInvariant →
      MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ωprob) →
      Measurable Q1 → Measurable Q2 →
      MeasureTheory.Measure.map Q1 MeasureTheory.volume = μ1 →
      MeasureTheory.Measure.map Q2 MeasureTheory.volume = μ2 →
      let n : ℝ := max (n1 : ℝ) (n2 : ℝ)
      ((m : ℝ) ≥ C * n ^ (5 / 4 : ℝ) * (r : ℝ) * Real.log n ∨
       ((r : ℝ) ≤ n ^ (1 / 5 : ℝ) ∧ (m : ℝ) ≥ C * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n)) →
      jointLowRankUniqueProb m hr1 hr2 sigma Ωprob Q1 Q2 ≥ 1 - c * n ^ (-3 : ℝ)

end Audit.A10219s36
