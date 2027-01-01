import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s1

abbrev Frame (d r : ℕ) : Type := Fin d → Fin r → ℝ

abbrev Mat (n1 n2 : ℕ) : Type := Fin n1 → Fin n2 → ℝ

def ambientSize (n1 n2 : ℕ) : ℕ := max n1 n2

def IsOrthonormalFrame {d r : ℕ} (U : Frame d r) : Prop :=
  ∀ k l : Fin r,
    (Finset.univ : Finset (Fin d)).sum (fun i => U i k * U i l) =
      if k = l then (1 : ℝ) else 0

def IsOrthogonal {d : ℕ} (Q : Fin d → Fin d → ℝ) : Prop :=
  ∀ i j : Fin d,
    (Finset.univ : Finset (Fin d)).sum (fun k => Q k i * Q k j) =
      if i = j then (1 : ℝ) else 0

noncomputable def rotateFrame (d r : ℕ) (Q : Fin d → Fin d → ℝ)
    (U : Frame d r) : Frame d r :=
  fun i k =>
    (Finset.univ : Finset (Fin d)).sum (fun a => Q i a * U a k)

def IsUniformStiefelMeasure (d r : ℕ)
    (μ : MeasureTheory.Measure (Frame d r)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  μ {U : Frame d r | IsOrthonormalFrame U} = 1 ∧
  ∀ Q : Fin d → Fin d → ℝ,
    IsOrthogonal Q →
      MeasureTheory.Measure.map (rotateFrame d r Q) μ = μ

def IsRandomOrthogonalCoupling (n1 n2 r : ℕ)
    (μ : MeasureTheory.Measure (Frame n1 r × Frame n2 r)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  IsUniformStiefelMeasure n1 r
    (MeasureTheory.Measure.map
      (fun P : Frame n1 r × Frame n2 r => P.1) μ) ∧
  IsUniformStiefelMeasure n2 r
    (MeasureTheory.Measure.map
      (fun P : Frame n1 r × Frame n2 r => P.2) μ)

noncomputable def modelMatrix {n1 n2 r : ℕ} (σ : Fin r → ℝ)
    (U : Frame n1 r) (V : Frame n2 r) : Mat n1 n2 :=
  fun i j =>
    (Finset.univ : Finset (Fin r)).sum
      (fun k => σ k * U i k * V j k)

noncomputable def matrixRank {n1 n2 : ℕ} (M : Mat n1 n2) : ℕ :=
  Module.finrank ℝ
    (Submodule.span ℝ
      (Set.range (fun i : Fin n1 => (fun j : Fin n2 => M i j))))

noncomputable def euclidSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sum (fun i => v i * v i)

noncomputable def spectralNorm {n1 n2 : ℕ} (X : Mat n1 n2) : ℝ :=
  Real.sqrt
    (sSup
      {t : ℝ |
        ∃ v : Fin n2 → ℝ,
          euclidSq v ≤ 1 ∧
            t =
              euclidSq
                (fun i : Fin n1 =>
                  (Finset.univ : Finset (Fin n2)).sum
                    (fun j => X i j * v j))})

noncomputable def innerProduct {n1 n2 : ℕ}
    (X Y : Mat n1 n2) : ℝ :=
  (Finset.univ : Finset (Fin n1)).sum
    (fun i =>
      (Finset.univ : Finset (Fin n2)).sum
        (fun j => X i j * Y i j))

noncomputable def nuclearNorm {n1 n2 : ℕ} (X : Mat n1 n2) : ℝ :=
  sSup
    {t : ℝ |
      ∃ Y : Mat n1 n2,
        spectralNorm Y ≤ 1 ∧ t = |innerProduct X Y|}

def EntryFeasible {n1 n2 : ℕ} (M X : Mat n1 n2)
    (Ω : Finset (Fin n1 × Fin n2)) : Prop :=
  ∀ p ∈ Ω, X p.1 p.2 = M p.1 p.2

noncomputable def IsSdpMinimizer {n1 n2 : ℕ} (M X : Mat n1 n2)
    (Ω : Finset (Fin n1 × Fin n2)) : Prop :=
  EntryFeasible M X Ω ∧
    ∀ Z : Mat n1 n2,
      EntryFeasible M Z Ω →
        nuclearNorm X ≤ nuclearNorm Z

noncomputable def IsUniqueRecovery {n1 n2 : ℕ} (M : Mat n1 n2)
    (Ω : Finset (Fin n1 × Fin n2)) : Prop :=
  IsSdpMinimizer M M Ω ∧
    ∀ X : Mat n1 n2,
      IsSdpMinimizer M X Ω → X = M

noncomputable def recoveryEvent {n1 n2 r : ℕ}
    (σ : Fin r → ℝ)
    (Ω : Finset (Fin n1 × Fin n2)) :
    Set (Frame n1 r × Frame n2 r) :=
  {P |
    matrixRank (modelMatrix σ P.1 P.2) = r ∧
      IsUniqueRecovery (modelMatrix σ P.1 P.2) Ω}

noncomputable def uniformEntryProbability (n1 n2 r m : ℕ)
    (μ : MeasureTheory.Measure (Frame n1 r × Frame n2 r))
    (σ : Fin r → ℝ) : ℝ :=
  let S : Finset (Finset (Fin n1 × Fin n2)) :=
    (Finset.univ : Finset (Finset (Fin n1 × Fin n2))).filter
      (fun Ω => Ω.card = m)
  if S.card = 0 then 0
  else
    (Finset.sum S
      (fun Ω => ENNReal.toReal (μ (recoveryEvent σ Ω)))) /
        (S.card : ℝ)

def claim_1 : Prop :=
  ∃ C c : ℝ,
    0 < C ∧ 0 < c ∧
      ∀ n1 n2 r m : ℕ,
        1 ≤ n1 →
        1 ≤ n2 →
        r ≤ n1 →
        r ≤ n2 →
        m ≤ n1 * n2 →
        ∀ σ : Fin r → ℝ,
          (∀ k : Fin r, 0 < σ k) →
          ∀ μ : MeasureTheory.Measure (Frame n1 r × Frame n2 r),
            IsRandomOrthogonalCoupling n1 n2 r μ →
              ((C *
                  ((ambientSize n1 n2 : ℝ) ^ ((5 : ℝ) / 4)) *
                  (r : ℝ) *
                  Real.log (ambientSize n1 n2 : ℝ) ≤ (m : ℝ)) →
                (1 - c / ((ambientSize n1 n2 : ℝ) ^ (3 : ℕ)) ≤
                  uniformEntryProbability n1 n2 r m μ σ)) ∧
              (((r : ℝ) ≤
                  (ambientSize n1 n2 : ℝ) ^ ((1 : ℝ) / 5)) →
                (C *
                  ((ambientSize n1 n2 : ℝ) ^ ((6 : ℝ) / 5)) *
                  (r : ℝ) *
                  Real.log (ambientSize n1 n2 : ℝ) ≤ (m : ℝ)) →
                (1 - c / ((ambientSize n1 n2 : ℝ) ^ (3 : ℕ)) ≤
                  uniformEntryProbability n1 n2 r m μ σ))

end Audit.A10219s1
