import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s3

noncomputable def expVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂P

noncomputable def covVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - expVal P X) * (Y ω - expVal P Y) ∂P

noncomputable def varVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  covVal P X X

noncomputable def covMatrix {Ω : Type} [MeasurableSpace Ω] {p : ℕ}
    (P : MeasureTheory.Measure Ω) (x : Ω → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of (fun i j => covVal P (fun ω => x ω i) (fun ω => x ω j))

lemma covMatrix_isHermitian {Ω : Type} [MeasurableSpace Ω] {p : ℕ}
    (P : MeasureTheory.Measure Ω) (x : Ω → Fin p → ℝ) :
    (covMatrix P x).IsHermitian := by
  ext i j
  simp [covMatrix, covVal, mul_comm]

noncomputable def matMaxEig {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsHermitian) : ℝ :=
  sSup (Set.range hA.eigenvalues)

noncomputable def matMinEig {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsHermitian) : ℝ :=
  sInf (Set.range hA.eigenvalues)

noncomputable def matInvSqrt {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsHermitian) : Matrix (Fin m) (Fin m) ℝ :=
  let U : Matrix (Fin m) (Fin m) ℝ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  U * Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) * U.transpose

noncomputable def trueModel {p : ℕ} (beta : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun i => beta i ≠ 0)

noncomputable def itrrsStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (targetSize : ℕ) (S : Finset (Fin p)) : Finset (Fin p) :=
  let XS : Matrix (Fin n) S ℝ := Matrix.of (fun r j => X r j.1)
  let w : S → ℝ :=
    (XS.transpose * XS + lam • (1 : Matrix S S ℝ))⁻¹.mulVec (XS.transpose.mulVec y)
  (S.attach.filter (fun i =>
    (S.attach.filter (fun j => |w i| < |w j| ∨ (|w i| = |w j| ∧ j.1 < i.1))).card <
      targetSize)).image Subtype.val

noncomputable def itrrsSubmodel {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (delta lam : ℝ) : ℕ → Finset (Fin p)
  | 0 => Finset.univ
  | m + 1 =>
    itrrsStep X y lam (Nat.floor (delta ^ (m + 1) * (p : ℝ))) (itrrsSubmodel X y delta lam m)

noncomputable def itrrsStopSteps (n p : ℕ) (delta : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ Nat.floor (delta ^ k * (p : ℝ)) < n then Nat.find h else 0

noncomputable def itrrsFinalSubmodel {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (delta lam : ℝ) : Finset (Fin p) :=
  itrrsSubmodel X y delta lam (itrrsStopSteps n p delta)

def linearModelSetup
    (Ω : ℕ → Type) (ms : ∀ n, MeasurableSpace (Ω n))
    (P : ∀ n, MeasureTheory.Measure (Ω n))
    (p : ℕ → ℕ)
    (beta : ∀ n, Fin (p n) → ℝ)
    (X : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (eps : ∀ n, Ω n → Fin n → ℝ)
    (x0 : ∀ n, Ω n → Fin (p n) → ℝ)
    (eps0 : ∀ n, Ω n → ℝ) : Prop :=
  (∀ n, MeasureTheory.IsProbabilityMeasure (P n)) ∧
  (∀ n, Measurable (X n) ∧ Measurable (eps n) ∧ Measurable (x0 n) ∧ Measurable (eps0 n)) ∧
  (∀ n, ProbabilityTheory.iIndepFun (fun i ω => X n ω i) (P n)) ∧
  (∀ n (i : Fin n), ProbabilityTheory.IdentDistrib (fun ω => X n ω i) (x0 n) (P n) (P n)) ∧
  (∀ n, ProbabilityTheory.iIndepFun (fun i ω => eps n ω i) (P n)) ∧
  (∀ n (i : Fin n), ProbabilityTheory.IdentDistrib (fun ω => eps n ω i) (eps0 n) (P n) (P n)) ∧
  (∀ n, ProbabilityTheory.IndepFun (X n) (eps n) (P n)) ∧
  (∀ n, ProbabilityTheory.IndepFun (x0 n) (eps0 n) (P n)) ∧
  (∀ n (i : Fin (p n)),
    MeasureTheory.MemLp (fun ω => x0 n ω i) 2 (P n) ∧
    expVal (P n) (fun ω => x0 n ω i) = 0 ∧
    varVal (P n) (fun ω => x0 n ω i) = 1) ∧
  (∀ n (i : Fin (p n)), 0 < (covMatrix_isHermitian (P n) (x0 n)).eigenvalues i)

noncomputable def zVec {Ω : Type} [MeasurableSpace Ω] {p : ℕ}
    (P : MeasureTheory.Measure Ω) (x0 : Ω → Fin p → ℝ) : Ω → Fin p → ℝ :=
  fun ω => (matInvSqrt (covMatrix P x0) (covMatrix_isHermitian P x0)).mulVec (x0 ω)

noncomputable def zMat {Ω : Type} [MeasurableSpace Ω] {n p : ℕ}
    (P : MeasureTheory.Measure Ω) (x0 : Ω → Fin p → ℝ)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) : Ω → Matrix (Fin n) (Fin p) ℝ :=
  fun ω => X ω * matInvSqrt (covMatrix P x0) (covMatrix_isHermitian P x0)

noncomputable def respVec {n p : ℕ}
    (beta : Fin p → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (eps : Fin n → ℝ) :
    Fin n → ℝ :=
  X.mulVec beta + eps

noncomputable def respScal {p : ℕ} (beta : Fin p → ℝ) (x : Fin p → ℝ) (e : ℝ) : ℝ :=
  ∑ i : Fin p, beta i * x i + e

lemma subGram_isHermitian {n p' : ℕ} (A : Matrix (Fin n) (Fin p') ℝ) (c : ℝ) :
    (c • (A * A.transpose)).IsHermitian := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

def propertyC
    (Ω : ℕ → Type) (ms : ∀ n, MeasurableSpace (Ω n))
    (P : ∀ n, MeasureTheory.Measure (Ω n))
    (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) : Prop :=
  ∃ c c1 C1 : ℝ, 1 < c ∧ 1 < c1 ∧ 0 < C1 ∧
    ∀ n, 1 ≤ n → ∀ (p' : ℕ) (ι : Fin p' → Fin (p n)),
      Function.Injective ι →
      c * (n : ℝ) < (p' : ℝ) →
      p' ≤ p n →
      let Zsub : Ω n → Matrix (Fin n) (Fin p') ℝ :=
        fun ω => Matrix.of (fun i j => Z n ω i (ι j))
      let M : Ω n → Matrix (Fin n) (Fin n) ℝ :=
        fun ω => (p' : ℝ)⁻¹ • (Zsub ω * (Zsub ω).transpose)
      (P n {ω | matMaxEig (M ω) (subGram_isHermitian (Zsub ω) (p' : ℝ)⁻¹) > c1 ∧
          matMinEig (M ω) (subGram_isHermitian (Zsub ω) (p' : ℝ)⁻¹) < c1⁻¹}).toReal ≤
        Real.exp (-C1 * (n : ℝ))

def conditions1to4
    (Ω : ℕ → Type) (ms : ∀ n, MeasurableSpace (Ω n))
    (P : ∀ n, MeasureTheory.Measure (Ω n))
    (p : ℕ → ℕ)
    (beta : ∀ n, Fin (p n) → ℝ)
    (X : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (x0 : ∀ n, Ω n → Fin (p n) → ℝ)
    (eps0 : ∀ n, Ω n → ℝ)
    (kappa tau : ℝ) : Prop :=
  (∃ xi : ℝ, 0 < xi ∧ xi < 1 - 2 * kappa ∧
    (∀ n, 1 ≤ n → n < p n) ∧
    (fun n : ℕ => Real.log (p n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ xi)) ∧
  ((∀ n, 1 ≤ n → ∀ Q : Matrix (Fin (p n)) (Fin (p n)) ℝ,
      Q.transpose * Q = 1 →
      MeasureTheory.Measure.map (fun ω => Q.mulVec (zVec (P n) (x0 n) ω)) (P n) =
        MeasureTheory.Measure.map (zVec (P n) (x0 n)) (P n)) ∧
    propertyC Ω ms P p (fun n => zMat (P n) (x0 n) (X n)) ∧
    (∃ sigma : ℝ, 0 < sigma ∧ ∀ n, 1 ≤ n →
      MeasureTheory.Measure.map (eps0 n) (P n) =
        ProbabilityTheory.gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩)) ∧
  (0 ≤ kappa ∧
    (fun n : ℕ => varVal (P n) (fun ω => respScal (beta n) (x0 n ω) (eps0 n ω)))
      =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ)) ∧
    ∃ c2 c3 : ℝ, 0 < c2 ∧ 0 < c3 ∧
      ∀ n, 1 ≤ n → ∀ i ∈ trueModel (beta n),
        c2 / (n : ℝ) ^ kappa ≤ |beta n i| ∧
        c3 ≤ |covVal (P n) (fun ω => (beta n i)⁻¹ * respScal (beta n) (x0 n ω) (eps0 n ω))
          (fun ω => x0 n ω i)|) ∧
  (0 ≤ tau ∧ ∃ c4 : ℝ, 0 < c4 ∧
    ∀ n, 1 ≤ n →
      matMaxEig (covMatrix (P n) (x0 n)) (covMatrix_isHermitian (P n) (x0 n)) ≤
        c4 * (n : ℝ) ^ tau)

def claim_1 : Prop :=
  ∀ (Ω : ℕ → Type) (ms : ∀ n, MeasurableSpace (Ω n))
    (P : ∀ n, MeasureTheory.Measure (Ω n))
    (p : ℕ → ℕ)
    (beta : ∀ n, Fin (p n) → ℝ)
    (X : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (eps : ∀ n, Ω n → Fin n → ℝ)
    (x0 : ∀ n, Ω n → Fin (p n) → ℝ)
    (eps0 : ∀ n, Ω n → ℝ)
    (kappa tau : ℝ)
    (lam delta : ℕ → ℝ),
    linearModelSetup Ω ms P p beta X eps x0 eps0 →
    conditions1to4 Ω ms P p beta X x0 eps0 kappa tau →
    2 * kappa + tau < 1 →
    (∀ᶠ n in Filter.atTop, 0 < lam n) →
    (∀ᶠ n in Filter.atTop, 0 < delta n ∧ delta n < 1) →
    Filter.Tendsto (fun n : ℕ => lam n * ((p n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ))⁻¹)
      Filter.atTop Filter.atTop →
    Filter.Tendsto (fun n : ℕ => delta n * (n : ℝ) ^ (1 - 2 * kappa - tau))
      Filter.atTop Filter.atTop →
    (∃ theta : ℝ, theta < 1 - 2 * kappa - tau ∧
      Filter.Tendsto (fun n : ℕ => delta n * (n : ℝ) ^ theta)
        Filter.atTop Filter.atTop) →
    ∃ C : ℝ, 0 < C ∧
      (fun n : ℕ =>
        1 - (P n {ω | trueModel (beta n) ⊆
          itrrsFinalSubmodel (X n ω) (respVec (beta n) (X n ω) (eps n ω))
            (delta n) (lam n)}).toReal)
        =O[Filter.atTop]
        (fun n : ℕ => Real.exp (-C * (n : ℝ) ^ (1 - 2 * kappa) / Real.log (n : ℝ)))

end Audit.A10236s3
