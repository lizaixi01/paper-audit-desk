import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3872s6

open MeasureTheory

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def dimShift (n : ℕ) : ℝ := (n : ℝ) + 4

noncomputable def fStar (n : ℕ) (f : Euc n → ℝ) : ℝ :=
  sInf (Set.range f)

noncomputable def Df (n : ℕ) (L : ℝ) (f : Euc n → ℝ)
    (x1 : Euc n) : ℝ :=
  Real.sqrt (2 * (f x1 - fStar n f) / L)

noncomputable def DX (n : ℕ) (x1 xstar : Euc n) : ℝ :=
  ‖x1 - xstar‖

noncomputable def SmoothL (n : ℕ) (L : ℝ)
    (f : Euc n → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y : Euc n,
    ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖

noncomputable def weightSum (n : ℕ) (L : ℝ) (N : ℕ)
    (gamma : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    (gamma k - 2 * L * dimShift n * (gamma k) ^ 2)

noncomputable def gammaSqSum (N : ℕ) (gamma : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (gamma k) ^ 2

noncomputable def gammaMixSum (N : ℕ) (L : ℝ)
    (gamma : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    (gamma k / 4 + L * (gamma k) ^ 2)

noncomputable def gammaLinSum (n : ℕ) (L : ℝ) (N : ℕ)
    (gamma : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    (gamma k + L * (dimShift n) ^ 2 * (gamma k) ^ 2)

noncomputable def Gmu {n : ℕ} {Ξ : Type} (mu : ℝ)
    (F : Euc n → Ξ → ℝ)
    (x : Euc n) (xi : Ξ)
    (u : Euc n) : Euc n :=
  ((F (x + mu • u) xi - F x xi) / mu) • u

noncomputable def traj {n : ℕ} {Ξ Ω : Type} (mu : ℝ)
    (F : Euc n → Ξ → ℝ)
    (gamma : ℕ → ℝ) (x1 : Euc n)
    (xi : ℕ → Ω → Ξ) (u : ℕ → Ω → Euc n) :
    ℕ → Ω → Euc n :=
  Nat.rec (motive := fun _ => Ω → Euc n)
    (fun _ => x1)
    (fun k prev ω =>
      prev ω - gamma (k + 1) •
        Gmu mu F (prev ω) (xi (k + 1) ω) (u (k + 1) ω))

noncomputable def outPoint {n : ℕ} {Ξ Ω : Type} (mu : ℝ)
    (F : Euc n → Ξ → ℝ)
    (gamma : ℕ → ℝ) (x1 : Euc n)
    (xi : ℕ → Ω → Ξ) (u : ℕ → Ω → Euc n)
    (R : Ω → ℕ) (ω : Ω) : Euc n :=
  traj mu F gamma x1 xi u (R ω - 1) ω

noncomputable def pastSigma {n : ℕ} {Ξ Ω : Type} [MeasurableSpace Ξ]
    (xi : ℕ → Ω → Ξ) (u : ℕ → Ω → Euc n) (R : Ω → ℕ)
    (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom
    { A : Set Ω |
      (∃ j : ℕ, 1 ≤ j ∧ j < k ∧
        ∃ B : Set Ξ, MeasurableSet B ∧ A = xi j ⁻¹' B) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j < k ∧
        ∃ B : Set (Euc n), MeasurableSet B ∧ A = u j ⁻¹' B) ∨
      (∃ r : ℕ, A = {ω : Ω | R ω = r}) }

noncomputable def oracleSigma {n : ℕ} {Ξ Ω : Type} [MeasurableSpace Ξ]
    (xi : ℕ → Ω → Ξ) (u : ℕ → Ω → Euc n) (R : Ω → ℕ)
    (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom
    { A : Set Ω |
      (∃ j : ℕ, 1 ≤ j ∧ j < k ∧
        ∃ B : Set Ξ, MeasurableSet B ∧ A = xi j ⁻¹' B) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
        ∃ B : Set (Euc n), MeasurableSet B ∧ A = u j ⁻¹' B) ∨
      (∃ r : ℕ, A = {ω : Ω | R ω = r}) }

noncomputable def fullSigma {n : ℕ} {Ξ Ω : Type} [MeasurableSpace Ξ]
    (xi : ℕ → Ω → Ξ) (u : ℕ → Ω → Euc n) (N : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.generateFrom
    { A : Set Ω |
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧
        ∃ B : Set Ξ, MeasurableSet B ∧ A = xi j ⁻¹' B) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧
        ∃ B : Set (Euc n), MeasurableSet B ∧ A = u j ⁻¹' B) }

noncomputable def CondGaussian {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (v : Ω → Euc n) (m : MeasurableSpace Ω) : Prop :=
  ∀ (t : Euc n) (A : Set Ω), @MeasurableSet Ω m A →
    MeasureTheory.integral P (Set.indicator A (fun ω : Ω =>
      Complex.exp (Complex.I * ((inner ℝ (v ω) t : ℝ) : ℂ)))) =
    Complex.exp (((-(‖t‖ ^ 2)) / 2 : ℝ) : ℂ) *
      (ENNReal.toReal (P A) : ℂ)

noncomputable def AdaptiveA1 {n : ℕ} {Ξ Ω : Type}
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (P : Measure Ω) (F : Euc n → Ξ → ℝ) (f : Euc n → ℝ)
    (G : Euc n → Ξ → Euc n) (mu : ℝ) (gamma : ℕ → ℝ)
    (x1 : Euc n) (xi : ℕ → Ω → Ξ) (u : ℕ → Ω → Euc n)
    (R : Ω → ℕ) (sigma : ℝ) (N : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ N →
    let xk : Ω → Euc n :=
      fun ω : Ω => traj mu F gamma x1 xi u (k - 1) ω;
    let m : MeasurableSpace Ω := oracleSigma xi u R k;
    Integrable (fun ω : Ω => G (xk ω) (xi k ω)) P ∧
    Integrable (fun ω : Ω => gradient f (xk ω)) P ∧
    Integrable (fun ω : Ω =>
      ‖G (xk ω) (xi k ω) - gradient f (xk ω)‖ ^ 2) P ∧
    (∀ A : Set Ω, @MeasurableSet Ω m A →
      MeasureTheory.integral P (Set.indicator A
        (fun ω : Ω =>
          G (xk ω) (xi k ω) - gradient f (xk ω))) = 0) ∧
    (∀ A : Set Ω, @MeasurableSet Ω m A →
      MeasureTheory.integral P (Set.indicator A
        (fun ω : Ω =>
          ‖G (xk ω) (xi k ω) - gradient f (xk ω)‖ ^ 2)) ≤
        sigma ^ 2 * ENNReal.toReal (P A))

noncomputable def AdaptiveA3 {n : ℕ} {Ξ Ω : Type}
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (P : Measure Ω) (F : Euc n → Ξ → ℝ) (f : Euc n → ℝ)
    (mu : ℝ) (gamma : ℕ → ℝ) (x1 : Euc n)
    (xi : ℕ → Ω → Ξ) (u : ℕ → Ω → Euc n)
    (R : Ω → ℕ) (N : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ N →
    let xk : Ω → Euc n :=
      fun ω : Ω => traj mu F gamma x1 xi u (k - 1) ω;
    let m : MeasurableSpace Ω := oracleSigma xi u R k;
    Integrable (fun ω : Ω => F (xk ω) (xi k ω)) P ∧
    Integrable (fun ω : Ω => f (xk ω)) P ∧
    (∀ A : Set Ω, @MeasurableSet Ω m A →
      MeasureTheory.integral P (Set.indicator A
        (fun ω : Ω => F (xk ω) (xi k ω) - f (xk ω))) = 0)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (L : ℝ), 0 < L →
  ∀ (f : Euc n → ℝ),
    SmoothL n L f →
    (∃ m : ℝ, ∀ x : Euc n, m ≤ f x) →
  ∀ (Ξ : Type) [MeasurableSpace Ξ],
  ∀ (Pxi : Measure Ξ), IsProbabilityMeasure Pxi →
  ∀ (F : Euc n → Ξ → ℝ),
    Measurable (fun p : Euc n × Ξ => F p.1 p.2) →
    (∀ x : Euc n, f x = MeasureTheory.integral Pxi (fun ξ : Ξ => F x ξ)) →
    (∀ᵐ z ∂Pxi, SmoothL n L (fun x : Euc n => F x z)) →
  ∀ (sigma : ℝ), 0 ≤ sigma →
  ∀ (Ω : Type) [MeasurableSpace Ω],
  ∀ (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (G : Euc n → Ξ → Euc n),
    Measurable (fun p : Euc n × Ξ => G p.1 p.2) →
  ∀ (xi : ℕ → Ω → Ξ),
    (∀ k : ℕ, Measurable (xi k)) →
  ∀ (u : ℕ → Ω → Euc n),
    (∀ k : ℕ, Measurable (u k)) →
  ∀ (mu : ℝ), 0 < mu →
  ∀ (x1 : Euc n),
  ∀ (gamma : ℕ → ℝ),
  ∀ (N : ℕ), 1 ≤ N →
    (∀ k ∈ Finset.Icc 1 N,
      0 < gamma k ∧ gamma k < 1 / (2 * dimShift n * L)) →
  ∀ (R : Ω → ℕ), Measurable R →
    (P {ω : Ω | ¬ (1 ≤ R ω ∧ R ω ≤ N)} = 0) →
    (∀ k : ℕ, 1 ≤ k → k ≤ N →
      CondGaussian P (u k) (pastSigma xi u R k)) →
    (∀ k ∈ Finset.Icc 1 N,
      ENNReal.toReal (P {ω : Ω | R ω = k}) =
        (gamma k - 2 * L * dimShift n * (gamma k) ^ 2) /
          weightSum n L N gamma) →
    (∀ k ∈ Finset.Icc 1 N, ∀ A : Set Ω,
      @MeasurableSet Ω (fullSigma xi u N) A →
        P ({ω : Ω | R ω = k} ∩ A) =
          P ({ω : Ω | R ω = k}) * P A) →
    AdaptiveA1 P F f G mu gamma x1 xi u R sigma N →
    AdaptiveA3 P F f mu gamma x1 xi u R N →
    ((1 / L) * MeasureTheory.integral P
        (fun ω : Ω =>
          ‖gradient f (outPoint mu F gamma x1 xi u R ω)‖ ^ 2) ≤
      (Df n L f x1 ^ 2 +
        2 * mu ^ 2 * dimShift n *
          (1 + L * (dimShift n) ^ 2 * gammaMixSum N L gamma) +
        2 * dimShift n * sigma ^ 2 * gammaSqSum N gamma) /
      weightSum n L N gamma) ∧
    (ConvexOn ℝ (Set.univ : Set (Euc n)) f →
      ∀ (xstar : Euc n), f xstar = fStar n f →
        MeasureTheory.integral P
            (fun ω : Ω =>
              f (outPoint mu F gamma x1 xi u R ω) - fStar n f) ≤
          (DX n x1 xstar ^ 2 +
            2 * mu ^ 2 * L * dimShift n * gammaLinSum n L N gamma +
            2 * dimShift n * sigma ^ 2 * gammaSqSum N gamma) /
          (2 * weightSum n L N gamma))

end Audit.A3872s6
