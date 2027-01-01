import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s3

noncomputable def vecNormSq (d : ℕ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (v i) ^ 2

noncomputable def dotVec (d : ℕ) (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

noncomputable def Xmul
    (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) :
    Fin n → ℝ :=
  fun i => ∑ j : Fin p, X i j * v j

noncomputable def XTmul
    (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin n → ℝ) :
    Fin p → ℝ :=
  fun j => ∑ i : Fin n, X i j * v i

noncomputable def IsometryBound
    (n p S : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (d : ℝ) : Prop :=
  0 ≤ d ∧
    ∀ (T : Finset (Fin p)), T.card ≤ S →
      ∀ c : Fin p → ℝ, (∀ j : Fin p, j ∉ T → c j = 0) →
        (1 - d) * vecNormSq p c ≤ vecNormSq n (Xmul n p X c) ∧
          vecNormSq n (Xmul n p X c) ≤ (1 + d) * vecNormSq p c

noncomputable def deltaConst
    (n p S : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  sInf {d : ℝ | IsometryBound n p S X d}

noncomputable def OrthogonalityBound
    (n p S S' : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (d : ℝ) : Prop :=
  0 ≤ d ∧
    ∀ (T T' : Finset (Fin p)),
      (∀ j : Fin p, j ∈ T → j ∉ T') →
        T.card ≤ S → T'.card ≤ S' →
          ∀ c c' : Fin p → ℝ,
            (∀ j : Fin p, j ∉ T → c j = 0) →
              (∀ j : Fin p, j ∉ T' → c' j = 0) →
                |dotVec n (Xmul n p X c) (Xmul n p X c')| ≤
                  d * Real.sqrt (vecNormSq p c) * Real.sqrt (vecNormSq p c')

noncomputable def thetaConst
    (n p S S' : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  sInf {d : ℝ | OrthogonalityBound n p S S' X d}

noncomputable def UnitNormColumns
    (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ j : Fin p, vecNormSq n (fun i : Fin n => X i j) = 1

noncomputable def FeasibleDantzig
    (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (σ lam : ℝ) (b : Fin p → ℝ) : Prop :=
  ∀ j : Fin p,
    |(XTmul n p X (fun i : Fin n => y i - Xmul n p X b i)) j| ≤ lam * σ

noncomputable def IsDantzigSelector
    (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (σ lam : ℝ) (bhat : Fin p → ℝ) : Prop :=
  FeasibleDantzig n p X y σ lam bhat ∧
    ∀ b : Fin p → ℝ,
      FeasibleDantzig n p X y σ lam b →
        (∑ j : Fin p, |bhat j|) ≤ ∑ j : Fin p, |b j|

noncomputable def DecayCondition
    (p : ℕ) (β : Fin p → ℝ) (R s : ℝ) : Prop :=
  0 < R ∧ 0 < s ∧ s ≤ 1 ∧
    ∀ (k : ℕ), 1 ≤ k → k ≤ p →
      ∀ T : Finset (Fin p), T.card = k →
        ∃ i : Fin p, i ∈ T ∧
          |β i| ≤ R * Real.rpow (k : ℝ) (-(1 / s))

noncomputable def noiseMeasure
    (n : ℕ) (σ : ℝ) : MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)))

noncomputable def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (Sstar : ℕ),
    1 ≤ Sstar →
    3 * Sstar ≤ p →
    UnitNormColumns n p X →
    deltaConst n p (2 * Sstar) X +
        thetaConst n p Sstar (2 * Sstar) X < 1 →
    ∃ C3 : ℝ, 0 < C3 ∧
      ∀ (σ R s : ℝ) (β : Fin p → ℝ),
        0 < σ →
        DecayCondition p β R s →
        ENNReal.toReal
            ((noiseMeasure n σ)
              {z : Fin n → ℝ |
                ∀ βhat : Fin p → ℝ,
                  IsDantzigSelector n p X
                      (fun i : Fin n => Xmul n p X β i + z i)
                      σ (Real.sqrt (2 * Real.log (p : ℝ))) βhat →
                    ∀ S : ℕ, 1 ≤ S → S ≤ Sstar →
                      vecNormSq p (fun j : Fin p => βhat j - β j) ≤
                        C3 * (2 * Real.log (p : ℝ)) *
                          ((S : ℝ) * σ ^ 2 +
                            R ^ 2 * Real.rpow (S : ℝ)
                              (-(2 * (1 / s - 1 / 2))))}) >
          1 - 1 / Real.sqrt (Real.pi * Real.log (p : ℝ))

end Audit.A10232s3
