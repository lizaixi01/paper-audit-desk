import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s5

open MeasureTheory

abbrev RVec (d : ℕ) : Type := Fin d → ℝ

noncomputable def eNorm {p : ℕ} (x : RVec p) : ℝ :=
  Real.sqrt (∑ i : Fin p, x i * x i)

noncomputable def eInner {p : ℕ} (x y : RVec p) : ℝ :=
  ∑ i : Fin p, x i * y i

noncomputable def cConst (d : ℕ) : ℝ :=
  Real.rpow Real.pi ((1 + (d : ℝ)) / 2) /
    Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def charSingle (p : ℕ) (μ : Measure (RVec p)) (t : RVec p) : ℂ :=
  ∫ x : RVec p,
    Complex.exp (Complex.I * ((eInner t x : ℝ) : ℂ)) ∂μ

noncomputable def charSelf (p : ℕ) (μ : Measure (RVec p))
    (t s : RVec p) : ℂ :=
  ∫ x : RVec p,
    Complex.exp (Complex.I * (((eInner t x + eInner s x) : ℝ) : ℂ)) ∂μ

noncomputable def margX (p q : ℕ)
    (μ : Measure (RVec p × RVec q)) : Measure (RVec p) :=
  μ.map (fun z => z.1)

noncomputable def margY (p q : ℕ)
    (μ : Measure (RVec p × RVec q)) : Measure (RVec q) :=
  μ.map (fun z => z.2)

noncomputable def charJoint (p q : ℕ)
    (μ : Measure (RVec p × RVec q))
    (t : RVec p) (s : RVec q) : ℂ :=
  ∫ z : RVec p × RVec q,
    Complex.exp (Complex.I * (((eInner t z.1 + eInner s z.2) : ℝ) : ℂ)) ∂μ

noncomputable def distCovSq (p q : ℕ)
    (μ : Measure (RVec p × RVec q)) : ℝ :=
  ∫ t : RVec p,
    (∫ s : RVec q,
      Complex.normSq
          (charJoint p q μ t s -
            charSingle p (margX p q μ) t * charSingle q (margY p q μ) s) /
        (cConst p * cConst q *
          Real.rpow (eNorm t) (1 + (p : ℝ)) *
          Real.rpow (eNorm s) (1 + (q : ℝ)))
      ∂(volume : Measure (RVec q)))
    ∂(volume : Measure (RVec p))

noncomputable def distVarSq (p : ℕ) (μ : Measure (RVec p)) : ℝ :=
  ∫ t : RVec p,
    (∫ s : RVec p,
      Complex.normSq
          (charSelf p μ t s - charSingle p μ t * charSingle p μ s) /
        (cConst p * cConst p *
          Real.rpow (eNorm t) (1 + (p : ℝ)) *
          Real.rpow (eNorm s) (1 + (p : ℝ)))
      ∂(volume : Measure (RVec p)))
    ∂(volume : Measure (RVec p))

noncomputable def distCorSq (p q : ℕ)
    (μ : Measure (RVec p × RVec q)) : ℝ :=
  let vx := distVarSq p (margX p q μ)
  let vy := distVarSq q (margY p q μ)
  if 0 < vx * vy then
    Real.sqrt (distCovSq p q μ / (vx * vy))
  else 0

noncomputable def distCor (p q : ℕ)
    (μ : Measure (RVec p × RVec q)) : ℝ :=
  Real.sqrt (distCorSq p q μ)

def independent (p q : ℕ)
    (μ : Measure (RVec p × RVec q)) : Prop :=
  μ = Measure.prod (margX p q μ) (margY p q μ)

def finiteFirstMoments (p q : ℕ)
    (μ : Measure (RVec p × RVec q)) : Prop :=
  Integrable (fun z : RVec p × RVec q => eNorm z.1) μ ∧
  Integrable (fun z : RVec p × RVec q => eNorm z.2) μ

noncomputable def aMat (n p : ℕ) (X : Fin n → RVec p) (k l : Fin n) : ℝ :=
  eNorm (X k - X l)

noncomputable def aRowMean (n p : ℕ) (X : Fin n → RVec p)
    (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, aMat n p X k l

noncomputable def aColMean (n p : ℕ) (X : Fin n → RVec p)
    (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, aMat n p X k l

noncomputable def aAllMean (n p : ℕ) (X : Fin n → RVec p) : ℝ :=
  (1 / ((n : ℝ) * (n : ℝ))) *
    ∑ k : Fin n, ∑ l : Fin n, aMat n p X k l

noncomputable def centeredA (n p : ℕ) (X : Fin n → RVec p)
    (k l : Fin n) : ℝ :=
  aMat n p X k l - aRowMean n p X k - aColMean n p X l +
    aAllMean n p X

noncomputable def bMat (n q : ℕ) (Y : Fin n → RVec q) (k l : Fin n) : ℝ :=
  eNorm (Y k - Y l)

noncomputable def bRowMean (n q : ℕ) (Y : Fin n → RVec q)
    (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, bMat n q Y k l

noncomputable def bColMean (n q : ℕ) (Y : Fin n → RVec q)
    (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, bMat n q Y k l

noncomputable def bAllMean (n q : ℕ) (Y : Fin n → RVec q) : ℝ :=
  (1 / ((n : ℝ) * (n : ℝ))) *
    ∑ k : Fin n, ∑ l : Fin n, bMat n q Y k l

noncomputable def centeredB (n q : ℕ) (Y : Fin n → RVec q)
    (k l : Fin n) : ℝ :=
  bMat n q Y k l - bRowMean n q Y k - bColMean n q Y l +
    bAllMean n q Y

noncomputable def empVarSq (n p : ℕ) (X : Fin n → RVec p) : ℝ :=
  (1 / ((n : ℝ) * (n : ℝ))) *
    ∑ k : Fin n, ∑ l : Fin n,
      centeredA n p X k l * centeredA n p X k l

noncomputable def empCovSq (n p q : ℕ)
    (X : Fin n → RVec p) (Y : Fin n → RVec q) : ℝ :=
  (1 / ((n : ℝ) * (n : ℝ))) *
    ∑ k : Fin n, ∑ l : Fin n,
      centeredA n p X k l * centeredB n q Y k l

noncomputable def empCorrSq (n p q : ℕ)
    (X : Fin n → RVec p) (Y : Fin n → RVec q) : ℝ :=
  let vx := empVarSq n p X
  let vy := empVarSq n q Y
  if 0 < vx * vy then
    Real.sqrt (empCovSq n p q X Y / (vx * vy))
  else 0

noncomputable def empCorr (n p q : ℕ)
    (X : Fin n → RVec p) (Y : Fin n → RVec q) : ℝ :=
  Real.sqrt (empCorrSq n p q X Y)

noncomputable def rowMul (p q : ℕ) (x : RVec p)
    (C : Matrix (Fin p) (Fin q) ℝ) : RVec q :=
  fun j : Fin q => ∑ i : Fin p, x i * C i j

def isOrthogonalRect (p q : ℕ)
    (C : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  (C * C.transpose = (1 : Matrix (Fin p) (Fin p) ℝ)) ∧
  (C.transpose * C = (1 : Matrix (Fin q) (Fin q) ℝ))

def claim_1 : Prop :=
  (∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (μ : Measure (RVec p × RVec q)),
      IsProbabilityMeasure μ →
      finiteFirstMoments p q μ →
        0 ≤ distCor p q μ ∧
        distCor p q μ ≤ 1 ∧
        (distCor p q μ = 0 ↔ independent p q μ)) ∧
  (∀ (n p q : ℕ), 0 < n → 0 < p → 0 < q →
    ∀ (X : Fin n → RVec p) (Y : Fin n → RVec q),
      0 ≤ empCorr n p q X Y ∧ empCorr n p q X Y ≤ 1) ∧
  (∀ (n p q : ℕ), 0 < n → 0 < p → 0 < q →
    ∀ (X : Fin n → RVec p) (Y : Fin n → RVec q),
      empCorr n p q X Y = 1 →
        ∃ (a : RVec q) (b : ℝ) (C : Matrix (Fin p) (Fin q) ℝ),
          b ≠ 0 ∧ isOrthogonalRect p q C ∧
            ∀ k : Fin n,
              Y k = a + b • rowMul p q (X k) C)

end Audit.A10234s5
