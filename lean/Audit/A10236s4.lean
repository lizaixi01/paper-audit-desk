import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s4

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

noncomputable def topKSubmodel {p : ℕ} (k : ℕ) (v : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun i =>
    (Finset.univ.filter (fun j => |v i| < |v j| ∨ (|v i| = |v j| ∧ j < i))).card < k)

noncomputable def trueModel {p : ℕ} (beta : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun i => beta i ≠ 0)

noncomputable def sisSubmodel {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (gamma : ℝ) : Finset (Fin p) :=
  topKSubmodel (Nat.floor (gamma * (n : ℝ))) (X.transpose.mulVec y)

noncomputable def restrictedIsometryConst {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (A : Matrix (Fin n) D ℝ) (S : ℕ) : ℝ :=
  sInf {delta : ℝ | 0 ≤ delta ∧
    ∀ T : Finset D, T.card ≤ S → ∀ v : T → ℝ,
      let normV2 : ℝ := ∑ j : T, (v j) ^ 2
      let normAv2 : ℝ := ∑ r : Fin n, (∑ j : T, A r j.1 * v j) ^ 2
      (1 - delta) * normV2 ≤ normAv2 ∧ normAv2 ≤ (1 + delta) * normV2}

noncomputable def restrictedOrthogonalityConst {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (A : Matrix (Fin n) D ℝ) (S S' : ℕ) : ℝ :=
  sInf {theta : ℝ | 0 ≤ theta ∧
    ∀ T T' : Finset D, Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
      ∀ (v : T → ℝ) (v' : T' → ℝ),
        |∑ r : Fin n, (∑ j : T, A r j.1 * v j) * (∑ j' : T', A r j'.1 * v' j')| ≤
          theta * Real.sqrt (∑ j : T, (v j) ^ 2) * Real.sqrt (∑ j' : T', (v' j') ^ 2)}

def isDantzigSolution {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (M : Finset (Fin p))
    (y : Fin n → ℝ) (lam_d sigma : ℝ) (bhat : M → ℝ) : Prop :=
  let XM : Matrix (Fin n) M ℝ := Matrix.of (fun r j => X r j.1)
  let res : M → ℝ := XM.transpose.mulVec (y - XM.mulVec bhat)
  (∀ j : M, |res j| ≤ lam_d * sigma) ∧
  (∀ zeta : M → ℝ,
    (∀ j : M, |(XM.transpose.mulVec (y - XM.mulVec zeta)) j| ≤ lam_d * sigma) →
    ∑ j : M, |bhat j| ≤ ∑ j : M, |zeta j|)

noncomputable def extendByZero {p : ℕ} (M : Finset (Fin p)) (bhat : M → ℝ) : Fin p → ℝ :=
  fun i => if h : i ∈ M then bhat ⟨i, h⟩ else 0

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
    (kappa tau sigma : ℝ) : Prop :=
  (∃ xi : ℝ, 0 < xi ∧ xi < 1 - 2 * kappa ∧
    (∀ n, 1 ≤ n → n < p n) ∧
    (fun n : ℕ => Real.log (p n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ xi)) ∧
  ((∀ n, 1 ≤ n → ∀ Q : Matrix (Fin (p n)) (Fin (p n)) ℝ,
      Q.transpose * Q = 1 →
      MeasureTheory.Measure.map (fun ω => Q.mulVec (zVec (P n) (x0 n) ω)) (P n) =
        MeasureTheory.Measure.map (zVec (P n) (x0 n)) (P n)) ∧
    propertyC Ω ms P p (fun n => zMat (P n) (x0 n) (X n)) ∧
    (0 < sigma ∧ ∀ n, 1 ≤ n →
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
    (kappa tau sigma : ℝ)
    (gamma : ℕ → ℝ)
    (t : ℝ),
    linearModelSetup Ω ms P p beta X eps x0 eps0 →
    conditions1to4 Ω ms P p beta X x0 eps0 kappa tau sigma →
    2 * kappa + tau < 1 →
    (∀ᶠ n in Filter.atTop, 0 < gamma n ∧ gamma n < 1) →
    (∃ theta : ℝ, 0 < theta ∧ theta < 1 - 2 * kappa - tau ∧
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto (fun n : ℕ => gamma n / (c * (n : ℝ) ^ (-theta)))
          Filter.atTop (nhds 1)) →
    t < 1 →
    Filter.Tendsto (fun n : ℕ =>
      (P n {ω |
        let M := sisSubmodel (X n ω) (respVec (beta n) (X n ω) (eps n ω)) (gamma n)
        let XM : Matrix (Fin n) M ℝ := Matrix.of (fun r j => X n ω r j.1)
        let s := (trueModel (beta n)).card
        restrictedIsometryConst XM (2 * s) + restrictedOrthogonalityConst XM s (2 * s) ≤ t}).toReal)
      Filter.atTop (nhds 1) →
    ∀ (bhat : ∀ n (ω : Ω n),
      sisSubmodel (X n ω) (respVec (beta n) (X n ω) (eps n ω)) (gamma n) → ℝ),
      (∀ n (ω : Ω n),
        let y := respVec (beta n) (X n ω) (eps n ω)
        let M := sisSubmodel (X n ω) y (gamma n)
        let d := M.card
        isDantzigSolution (X n ω) M y (Real.sqrt (2 * Real.log (d : ℝ))) sigma (bhat n ω)) →
      Filter.Tendsto (fun n : ℕ =>
        (P n {ω |
          let y := respVec (beta n) (X n ω) (eps n ω)
          let M := sisSubmodel (X n ω) y (gamma n)
          let d := M.card
          let s := (trueModel (beta n)).card
          let C : ℝ := 32 / (1 - t) ^ 2
          ∑ i : Fin (p n), (extendByZero M (bhat n ω) i - beta n i) ^ 2 ≤
            C * Real.log (d : ℝ) * (s : ℝ) * sigma ^ 2}).toReal)
        Filter.atTop (nhds 1)

end Audit.A10236s4
