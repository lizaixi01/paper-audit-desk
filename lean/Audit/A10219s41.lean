import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s41

noncomputable def nuclearNorm {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  let hH : (X.transpose * X).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  ∑ k : Fin n2, Real.sqrt (hH.eigenvalues k)

noncomputable def matToLin {n1 n2 : ℕ} (M : Matrix (Fin n1) (Fin n2) ℝ) :
    EuclideanSpace ℝ (Fin n2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n1) :=
  (WithLp.linearEquiv 2 ℝ (Fin n1 → ℝ)).symm.toLinearMap.comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n2 → ℝ)).toLinearMap)

noncomputable def subspaceCoherence (d : ℕ) [NeZero d]
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  letI : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  let r : ℕ := Module.finrank ℝ U
  ((d : ℝ) / (r : ℝ)) *
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin d =>
        ‖(U.orthogonalProjectionOnto (EuclideanSpace.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ ^ 2)

open Classical in
noncomputable def randomOrthRecoveryProb {n1 n2 r : ℕ} (m : ℕ)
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
      ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
        (∀ p ∈ Om, X p.1 p.2 = M p.1 p.2) →
        nuclearNorm X ≤ nuclearNorm M →
        X = M)
    ENNReal.ofReal ((good.card : ℝ) / (allOm.card : ℝ))

def claim_1 : Prop :=
  ∃ C0 C1 c0 C c : ℝ, 0 < C0 ∧ 0 < C1 ∧ 0 < c0 ∧ 0 < C ∧ 0 < c ∧
    ∀ (n1 n2 r m : ℕ) [NeZero n1] [NeZero n2]
      (hr1 : r ≤ n1) (hr2 : r ≤ n2)
      (sigma : Fin r → ℝ)
      (μ1 : MeasureTheory.Measure (Matrix.orthogonalGroup (Fin n1) ℝ))
      (μ2 : MeasureTheory.Measure (Matrix.orthogonalGroup (Fin n2) ℝ))
      (Ωprob : Type) [MeasureTheory.MeasureSpace Ωprob]
      (Q1 : Ωprob → Matrix.orthogonalGroup (Fin n1) ℝ)
      (Q2 : Ωprob → Matrix.orthogonalGroup (Fin n2) ℝ),
      m ≤ n1 * n2 →
      (∀ k, 0 < sigma k) →
      MeasureTheory.IsProbabilityMeasure μ1 → μ1.IsMulLeftInvariant →
      MeasureTheory.IsProbabilityMeasure μ2 → μ2.IsMulLeftInvariant →
      MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ωprob) →
      Measurable Q1 → Measurable Q2 →
      MeasureTheory.Measure.map Q1 MeasureTheory.volume = μ1 →
      MeasureTheory.Measure.map Q2 MeasureTheory.volume = μ2 →
      let n : ℝ := max (n1 : ℝ) (n2 : ℝ)
      2 ≤ n →
      (r : ℝ) > Real.log n →
      (MeasureTheory.volume.real {ω : Ωprob |
        let M : Matrix (Fin n1) (Fin n2) ℝ :=
          ∑ k : Fin r, sigma k • Matrix.of (fun i j =>
            (Q1 ω).1 i ⟨k, lt_of_lt_of_le k.isLt hr1⟩ *
            (Q2 ω).1 j ⟨k, lt_of_lt_of_le k.isLt hr2⟩)
        let U : Submodule ℝ (EuclideanSpace ℝ (Fin n1)) := LinearMap.range (matToLin M)
        let V : Submodule ℝ (EuclideanSpace ℝ (Fin n2)) := LinearMap.range (matToLin M.transpose)
        subspaceCoherence n1 U ≤ C0 ∧ subspaceCoherence n2 V ≤ C0 ∧
        ∀ i : Fin n1, ∀ j : Fin n2,
          |∑ k : Fin r,
            (Q1 ω).1 i ⟨k, lt_of_lt_of_le k.isLt hr1⟩ *
            (Q2 ω).1 j ⟨k, lt_of_lt_of_le k.isLt hr2⟩| ≤
          C1 * Real.log n * Real.sqrt ((r : ℝ) / ((n1 : ℝ) * (n2 : ℝ)))} ≥
        1 - c0 * n ^ (-3 : ℝ) * Real.log n) ∧
      (((m : ℝ) ≥ C * n ^ (5 / 4 : ℝ) * (r : ℝ) * Real.log n ∨
        ((r : ℝ) ≤ n ^ (1 / 5 : ℝ) ∧ (m : ℝ) ≥ C * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n)) →
       randomOrthRecoveryProb m hr1 hr2 sigma Ωprob Q1 Q2 ≥ 1 - c * n ^ (-3 : ℝ))

end Audit.A10219s41
