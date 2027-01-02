import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s6

noncomputable def projInZero (n p : ℕ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of (fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0)

noncomputable def diagNByP {n p : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of (fun i j => if (i : ℕ) = (j : ℕ) then v i else 0)

noncomputable def diagGrassmann (n p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (fun j : Fin p => if (j : ℕ) < n then (1 : ℝ) else 0)

def isOrthogonal {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Q.transpose * Q = 1

def grassmannManifold (p n : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {g | ∃ U : Matrix (Fin p) (Fin p) ℝ, isOrthogonal U ∧
    g = U.transpose * diagGrassmann n p * U}

def isUniformOnOrthogonal (p : ℕ)
    (muO : MeasureTheory.Measure (Matrix.orthogonalGroup (Fin p) ℝ)) : Prop :=
  MeasureTheory.IsProbabilityMeasure muO ∧
  ∀ Q : Matrix.orthogonalGroup (Fin p) ℝ,
    MeasureTheory.Measure.map (fun U => Q * U) muO = muO

def isUniformOnGrassmann (p n : ℕ)
    (muG : MeasureTheory.Measure (Matrix (Fin p) (Fin p) ℝ)) : Prop :=
  MeasureTheory.IsProbabilityMeasure muG ∧
  muG (grassmannManifold p n)ᶜ = 0 ∧
  ∀ Q : Matrix (Fin p) (Fin p) ℝ, isOrthogonal Q →
    MeasureTheory.Measure.map (fun g => Q.transpose * g * Q) muG = muG

def isMoorePenrosePinv {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A * B * A = A ∧
  B * A * B = B ∧
  (A * B).transpose = A * B ∧
  (B * A).transpose = B * A

lemma zzT_isHermitian {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) :
    (Z * Z.transpose).IsHermitian := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (n p : ℕ)
    (Z : Ω → Matrix (Fin n) (Fin p) ℝ)
    (z0 : Ω → Fin p → ℝ)
    (U : Ω → Matrix (Fin p) (Fin p) ℝ)
    (Zpinv : Ω → Matrix (Fin p) (Fin p) ℝ)
    (muO : MeasureTheory.Measure (Matrix.orthogonalGroup (Fin p) ℝ))
    (muG : MeasureTheory.Measure (Matrix (Fin p) (Fin p) ℝ)),
    MeasureTheory.IsProbabilityMeasure P →
    n < p →
    Measurable Z →
    Measurable z0 →
    Measurable U →
    ProbabilityTheory.iIndepFun (fun i ω => Z ω i) P →
    (∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω => Z ω i) z0 P P) →
    MeasureTheory.Measure.AbsolutelyContinuous (MeasureTheory.Measure.map z0 P)
      MeasureTheory.volume →
    (∀ Q : Matrix (Fin p) (Fin p) ℝ, isOrthogonal Q →
      MeasureTheory.Measure.map (fun ω => Q.mulVec (z0 ω)) P =
        MeasureTheory.Measure.map z0 P) →
    isUniformOnOrthogonal p muO →
    isUniformOnGrassmann p n muG →
    (∀ ω, isOrthogonal (U ω)) →
    (∀ᵐ ω ∂P,
      let hZZ := zzT_isHermitian (Z ω)
      let V : Matrix (Fin n) (Fin n) ℝ := (hZZ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      let mu : Fin n → ℝ := hZZ.eigenvalues
      Z ω = V * diagNByP (fun i => Real.sqrt (mu i)) * U ω ∧
      projInZero n p * U ω = Matrix.diagonal (fun i => (Real.sqrt (mu i))⁻¹) * V.transpose * Z ω) →
    (∀ ω, isMoorePenrosePinv ((Z ω).transpose * Z ω) (Zpinv ω)) →
    let muEig : Ω → Fin n → ℝ := fun ω => (zzT_isHermitian (Z ω)).eigenvalues
    let inU : Ω → Matrix (Fin n) (Fin p) ℝ := fun ω => projInZero n p * U ω
    let S : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω => Zpinv ω * ((Z ω).transpose * Z ω)
    MeasureTheory.Measure.map inU P =
      MeasureTheory.Measure.map (fun g : Matrix.orthogonalGroup (Fin p) ℝ =>
        projInZero n p * (g : Matrix (Fin p) (Fin p) ℝ)) muO ∧
    ProbabilityTheory.IndepFun muEig inU P ∧
    MeasureTheory.Measure.map S P = muG

end Audit.A10236s6
