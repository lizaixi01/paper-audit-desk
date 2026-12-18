import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6675

open scoped Matrix BigOperators

-- ============================================================================
-- Part 1: Core Definitions (Frobenius, Nuclear Norm, SVT, Subdifferential)
-- ============================================================================

def frobInner {n₁ n₂ : ℕ} (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  ∑ i, ∑ j, X i j * Y i j

def frobNormSq {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  frobInner X X

noncomputable def frobNorm {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  Real.sqrt (frobNormSq X)

def vecInner {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ i, u i * v i

def vecNormSq {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  vecInner u u

noncomputable def vecNorm {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  Real.sqrt (vecNormSq u)

def posPartVec {m : ℕ} (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i => max (u i) 0

def projOmega {n₁ n₂ : ℕ} (Ω : Finset (Fin n₁ × Fin n₂))
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.of fun i j => if (i, j) ∈ Ω then X i j else 0

def linAdjoint {n₁ n₂ m : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin m → ℝ))
    (y : Fin m → ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.of fun i j => vecInner y (A (Matrix.single i j 1))

noncomputable def linOpNorm {n₁ n₂ m : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin m → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (Fin n₁) (Fin n₂) ℝ, frobNorm X = 1 ∧ r = vecNorm (A X)}

noncomputable def nuclearNorm {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  ∑ i : Fin n₂, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

noncomputable def svtOp {n₁ n₂ : ℕ} (τ : ℝ) (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  let hH := Matrix.isHermitian_conjTranspose_mul_self Y
  let V : Matrix (Fin n₂) (Fin n₂) ℝ := hH.eigenvectorUnitary
  Y * (V * Matrix.diagonal (fun i =>
    let σ := Real.sqrt (hH.eigenvalues i)
    if τ < σ then (σ - τ) / σ else 0) * Vᵀ)

noncomputable def fTau {n₁ n₂ : ℕ} (τ : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  τ * nuclearNorm X + (1 / 2) * frobNormSq X

def Subgrad {n₁ n₂ : ℕ} (f : Matrix (Fin n₁) (Fin n₂) ℝ → ℝ)
    (X Z : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  ∀ W : Matrix (Fin n₁) (Fin n₂) ℝ, f X + frobInner Z (W - X) ≤ f W

noncomputable def lagrangian {n₁ n₂ m : ℕ} (τ : ℝ)
    (F : Matrix (Fin n₁) (Fin n₂) ℝ → Fin m → ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) : ℝ :=
  fTau τ X + vecInner y (F X)

def IsPrimalDualOptimal {n₁ n₂ m : ℕ} (τ : ℝ)
    (F : Matrix (Fin n₁) (Fin n₂) ℝ → Fin m → ℝ)
    (X_star : Matrix (Fin n₁) (Fin n₂) ℝ) (y_star : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ y_star i) ∧
  (∀ X, lagrangian τ F X_star y_star ≤ lagrangian τ F X y_star) ∧
  (∀ y, (∀ i, 0 ≤ y i) → lagrangian τ F X_star y ≤ lagrangian τ F X_star y_star)

noncomputable def svtMC_Y {n₁ n₂ : ℕ} (τ : ℝ) (Ω : Finset (Fin n₁ × Fin n₂))
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (δ : ℕ → ℝ) : ℕ → Matrix (Fin n₁) (Fin n₂) ℝ
  | 0 => 0
  | k + 1 => svtMC_Y τ Ω M δ k + δ k • projOmega Ω (M - svtOp τ (svtMC_Y τ Ω M δ k))

noncomputable def svtMC_X {n₁ n₂ : ℕ} (τ : ℝ) (Ω : Finset (Fin n₁ × Fin n₂))
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (δ : ℕ → ℝ) (k : ℕ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  svtOp τ (svtMC_Y τ Ω M δ k)

noncomputable def svtLin_y {n₁ n₂ m : ℕ} (τ : ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin m → ℝ))
    (b : Fin m → ℝ) (δ : ℕ → ℝ) : ℕ → Fin m → ℝ
  | 0 => 0
  | k + 1 => fun i => svtLin_y τ A b δ k i +
      δ k * (b i - A (svtOp τ (linAdjoint A (svtLin_y τ A b δ k))) i)

noncomputable def svtLin_X {n₁ n₂ m : ℕ} (τ : ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin m → ℝ))
    (b : Fin m → ℝ) (δ : ℕ → ℝ) (k : ℕ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  svtOp τ (linAdjoint A (svtLin_y τ A b δ k))

-- ============================================================================
-- Part 2: Formalized Claims (All 7 Core Results of arXiv:0810.3286v1)
-- ============================================================================

/-- Theorem 2.1: Singular value shrinkage operator is the proximal operator of the nuclear norm. -/
def claim_1 : Prop :=
  ∀ {n₁ n₂ : ℕ} (τ : ℝ) (Y : Matrix (Fin n₁) (Fin n₂) ℝ), 0 ≤ τ →
    (∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
      (1 / 2) * frobNormSq (svtOp τ Y - Y) + τ * nuclearNorm (svtOp τ Y) ≤
        (1 / 2) * frobNormSq (X - Y) + τ * nuclearNorm X) ∧
    (∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
      (∀ W : Matrix (Fin n₁) (Fin n₂) ℝ,
        (1 / 2) * frobNormSq (X - Y) + τ * nuclearNorm X ≤
          (1 / 2) * frobNormSq (W - Y) + τ * nuclearNorm W) →
      X = svtOp τ Y)

/-- Theorem 3.1: As τ → ∞, the solution X_τ* of (3.4) converges to the minimum
Frobenius-norm nuclear-norm minimizer X_∞ of (1.5). -/
def claim_2 : Prop :=
  ∀ {n₁ n₂ m : ℕ} (f : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ → ℝ),
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∀ i, LowerSemicontinuous (f i)) →
    ∀ (X_star : ℝ → Matrix (Fin n₁) (Fin n₂) ℝ) (X_inf : Matrix (Fin n₁) (Fin n₂) ℝ),
      (∀ τ > 0, (∀ i, f i (X_star τ) ≤ 0) ∧
        ∀ X, (∀ i, f i X ≤ 0) → fTau τ (X_star τ) ≤ fTau τ X) →
      ((∀ i, f i X_inf ≤ 0) ∧
        (∀ X, (∀ i, f i X ≤ 0) → nuclearNorm X_inf ≤ nuclearNorm X) ∧
        (∀ X, (∀ i, f i X ≤ 0) → nuclearNorm X = nuclearNorm X_inf →
          frobNormSq X_inf ≤ frobNormSq X)) →
      Filter.Tendsto (fun τ => frobNorm (X_star τ - X_inf)) Filter.atTop (nhds 0)

/-- Lemma 4.1: Strong monotonicity of subgradients of f_τ. -/
def claim_3 : Prop :=
  ∀ {n₁ n₂ : ℕ} (τ : ℝ), 0 ≤ τ →
    ∀ (X X' Z Z' : Matrix (Fin n₁) (Fin n₂) ℝ),
      Subgrad (fTau τ) X Z → Subgrad (fTau τ) X' Z' →
      frobNormSq (X - X') ≤ frobInner (Z - Z') (X - X')

/-- Theorem 4.2: Convergence of SVT iterations for matrix completion. -/
def claim_4 : Prop :=
  ∀ {n₁ n₂ : ℕ} (τ : ℝ) (Ω : Finset (Fin n₁ × Fin n₂))
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (δ : ℕ → ℝ),
    0 < τ →
    (∃ δ_min δ_max : ℝ, 0 < δ_min ∧ δ_max < 2 ∧
      ∀ k, δ_min ≤ δ k ∧ δ k ≤ δ_max) →
    ∃ X_star : Matrix (Fin n₁) (Fin n₂) ℝ,
      (projOmega Ω X_star = projOmega Ω M ∧
        ∀ X, projOmega Ω X = projOmega Ω M → fTau τ X_star ≤ fTau τ X) ∧
      (∀ X, projOmega Ω X = projOmega Ω M →
        (∀ W, projOmega Ω W = projOmega Ω M → fTau τ X ≤ fTau τ W) → X = X_star) ∧
      Filter.Tendsto (fun k => frobNorm (svtMC_X τ Ω M δ k - X_star)) Filter.atTop (nhds 0)

/-- Lemma 4.3: Primal-dual projection fixed-point identity. -/
def claim_5 : Prop :=
  ∀ {n₁ n₂ m : ℕ} (τ : ℝ) (F : Matrix (Fin n₁) (Fin n₂) ℝ → Fin m → ℝ)
    (X_star : Matrix (Fin n₁) (Fin n₂) ℝ) (y_star : Fin m → ℝ),
    IsPrimalDualOptimal τ F X_star y_star →
    ∀ δ : ℝ, 0 < δ →
      y_star = posPartVec (fun i => y_star i + δ * F X_star i)

/-- Theorem 4.4: General convergence theorem for convex constraints under strong duality. -/
def claim_6 : Prop :=
  ∀ {n₁ n₂ m : ℕ} (τ L : ℝ) (F : Matrix (Fin n₁) (Fin n₂) ℝ → Fin m → ℝ)
    (δ : ℕ → ℝ) (X : ℕ → Matrix (Fin n₁) (Fin n₂) ℝ) (y : ℕ → Fin m → ℝ),
    0 < τ → 0 < L →
    (∀ i, ConvexOn ℝ Set.univ (fun M => F M i)) →
    (∀ M₁ M₂, vecNorm (fun i => F M₁ i - F M₂ i) ≤ L * frobNorm (M₁ - M₂)) →
    (∃ δ_min δ_max : ℝ, 0 < δ_min ∧ δ_max < 2 / L ^ 2 ∧
      ∀ k, δ_min ≤ δ k ∧ δ k ≤ δ_max) →
    (∃ X_star y_star, IsPrimalDualOptimal τ F X_star y_star) →
    (∀ i, 0 ≤ y 0 i) →
    (∀ k, (∀ W, lagrangian τ F (X k) (y k) ≤ lagrangian τ F W (y k)) ∧
      y (k + 1) = posPartVec (fun i => y k i + δ k * F (X k) i)) →
    ∃ X_star : Matrix (Fin n₁) (Fin n₂) ℝ,
      ((∀ i, F X_star i ≤ 0) ∧ ∀ W, (∀ i, F W i ≤ 0) → fTau τ X_star ≤ fTau τ W) ∧
      (∀ W, (∀ i, F W i ≤ 0) →
        (∀ Z, (∀ i, F Z i ≤ 0) → fTau τ W ≤ fTau τ Z) → W = X_star) ∧
      Filter.Tendsto (fun k => frobNorm (X k - X_star)) Filter.atTop (nhds 0)

/-- Corollary 4.5: Convergence of SVT iterations for general linear equality constraints. -/
def claim_7 : Prop :=
  ∀ {n₁ n₂ m : ℕ} (τ : ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin m → ℝ))
    (b : Fin m → ℝ) (δ : ℕ → ℝ),
    0 < τ →
    (∃ X₀, A X₀ = b) →
    0 < linOpNorm A →
    (∃ δ_min δ_max : ℝ, 0 < δ_min ∧ δ_max < 2 / (linOpNorm A) ^ 2 ∧
      ∀ k, δ_min ≤ δ k ∧ δ k ≤ δ_max) →
    ∃ X_star : Matrix (Fin n₁) (Fin n₂) ℝ,
      (A X_star = b ∧ ∀ X, A X = b → fTau τ X_star ≤ fTau τ X) ∧
      (∀ X, A X = b → (∀ W, A W = b → fTau τ X ≤ fTau τ W) → X = X_star) ∧
      Filter.Tendsto (fun k => frobNorm (svtLin_X τ A b δ k - X_star)) Filter.atTop (nhds 0)

-- ============================================================================
-- Part 3: Elementary Frobenius & Vector Inner Product Algebra
-- ============================================================================

private lemma frobInner_comm {n₁ n₂ : ℕ} (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner X Y = frobInner Y X := by
  unfold frobInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma frobInner_add_left {n₁ n₂ : ℕ} (X Y Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner (X + Y) Z = frobInner X Z + frobInner Y Z := by
  unfold frobInner
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frobInner_add_right {n₁ n₂ : ℕ} (X Y Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner X (Y + Z) = frobInner X Y + frobInner X Z := by
  rw [frobInner_comm, frobInner_add_left, frobInner_comm Y X, frobInner_comm Z X]

private lemma frobInner_sub_left {n₁ n₂ : ℕ} (X Y Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner (X - Y) Z = frobInner X Z - frobInner Y Z := by
  unfold frobInner
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma frobInner_sub_right {n₁ n₂ : ℕ} (X Y Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner X (Y - Z) = frobInner X Y - frobInner X Z := by
  rw [frobInner_comm, frobInner_sub_left, frobInner_comm Y X, frobInner_comm Z X]

private lemma frobInner_smul_left {n₁ n₂ : ℕ} (c : ℝ) (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner (c • X) Y = c * frobInner X Y := by
  unfold frobInner
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma frobInner_smul_right {n₁ n₂ : ℕ} (c : ℝ) (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner X (c • Y) = c * frobInner X Y := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

private lemma frobInner_zero_left {n₁ n₂ : ℕ} (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner 0 Y = 0 := by
  simp [frobInner]

private lemma frobInner_zero_right {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner X 0 = 0 := by
  simp [frobInner]

private lemma frobInner_eq_trace {n₁ n₂ : ℕ} (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner X Y = (Xᵀ * Y).trace := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma frobNormSq_nonneg {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ frobNormSq X := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma frobNorm_nonneg {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

private lemma frobNorm_sq {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (frobNorm X) ^ 2 = frobNormSq X :=
  Real.sq_sqrt (frobNormSq_nonneg X)

private lemma frobNormSq_eq_zero_iff {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobNormSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    unfold frobNormSq frobInner at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => mul_self_nonneg (X a b)).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_self_nonneg (X i b)).mp hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl
    simp [frobNormSq, frobInner]

private lemma frobNorm_eq_zero_iff {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobNorm X = 0 ↔ X = 0 := by
  unfold frobNorm
  rw [Real.sqrt_eq_zero (frobNormSq_nonneg X), frobNormSq_eq_zero_iff]

private lemma frobNormSq_add {n₁ n₂ : ℕ} (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobNormSq (X + Y) = frobNormSq X + 2 * frobInner X Y + frobNormSq Y := by
  unfold frobNormSq
  rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm Y X]
  ring

private lemma frobNormSq_sub {n₁ n₂ : ℕ} (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobNormSq (X - Y) = frobNormSq X - 2 * frobInner X Y + frobNormSq Y := by
  unfold frobNormSq
  rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_comm Y X]
  ring

private lemma frobNormSq_smul {n₁ n₂ : ℕ} (c : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobNormSq (c • X) = c ^ 2 * frobNormSq X := by
  unfold frobNormSq
  rw [frobInner_smul_left, frobInner_smul_right]
  ring

private lemma frobNorm_smul {n₁ n₂ : ℕ} (c : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobNorm (c • X) = |c| * frobNorm X := by
  unfold frobNorm
  rw [frobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma vecInner_comm {m : ℕ} (u v : Fin m → ℝ) : vecInner u v = vecInner v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma vecInner_add_left {m : ℕ} (u v w : Fin m → ℝ) :
    vecInner (u + v) w = vecInner u w + vecInner v w := by
  simp [vecInner, add_mul, Finset.sum_add_distrib]

private lemma vecInner_sub_left {m : ℕ} (u v w : Fin m → ℝ) :
    vecInner (u - v) w = vecInner u w - vecInner v w := by
  simp [vecInner, sub_mul, Finset.sum_sub_distrib]

private lemma vecInner_smul_left {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    vecInner (c • u) v = c * vecInner u v := by
  simp [vecInner, mul_assoc, ← Finset.mul_sum]

private lemma vecNormSq_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ vecNormSq u := by
  unfold vecNormSq vecInner
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma vecNorm_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

private lemma vecNorm_sq {m : ℕ} (u : Fin m → ℝ) : (vecNorm u) ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

private lemma vecInner_le_mul_vecNorm {m : ℕ} (u v : Fin m → ℝ) :
    vecInner u v ≤ vecNorm u * vecNorm v := by
  have hcs : (vecInner u v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
    unfold vecNormSq vecInner
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h1 : vecInner u v ≤ Real.sqrt (vecNormSq u * vecNormSq v) := by
    calc vecInner u v ≤ |vecInner u v| := le_abs_self _
      _ = Real.sqrt ((vecInner u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (vecNormSq u * vecNormSq v) := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_mul (vecNormSq_nonneg u)] at h1

private lemma vecNormSq_add {m : ℕ} (u v : Fin m → ℝ) :
    vecNormSq (u + v) = vecNormSq u + 2 * vecInner u v + vecNormSq v := by
  unfold vecNormSq vecInner
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, mul_comm (v _) (u _)]
  ring

private lemma vecNormSq_smul {m : ℕ} (c : ℝ) (u : Fin m → ℝ) :
    vecNormSq (c • u) = c ^ 2 * vecNormSq u := by
  unfold vecNormSq
  rw [vecInner_smul_left, vecInner_comm, vecInner_smul_left, vecInner_comm]
  ring

private lemma posPartVec_nonexpansive {m : ℕ} (u v : Fin m → ℝ) :
    vecNormSq (posPartVec u - posPartVec v) ≤ vecNormSq (u - v) := by
  unfold vecNormSq vecInner posPartVec
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have habs : |max (u i) 0 - max (v i) 0| ≤ |u i - v i| := by
    rcases le_total (u i) 0 with hu | hu <;> rcases le_total (v i) 0 with hv | hv <;>
      simp [hu, hv, abs_le] <;>
      constructor <;> linarith [abs_nonneg (u i - v i), le_abs_self (u i - v i),
        neg_le_abs (u i - v i)]
  nlinarith [sq_abs (max (u i) 0 - max (v i) 0), sq_abs (u i - v i),
    abs_nonneg (max (u i) 0 - max (v i) 0), abs_nonneg (u i - v i)]

-- ============================================================================
-- Part 4: Spectral / Nuclear Norm / Von Neumann / SVT Theory
-- ============================================================================

private lemma eig_unitary_mul_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma eig_transpose_mul_unitary {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma spectral_diag_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal hA.eigenvalues := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] at hspec
  set V : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hV1 : Vᵀ * V = 1 := eig_transpose_mul_unitary hA
  calc Vᵀ * A * V
      = Vᵀ * (V * Matrix.diagonal hA.eigenvalues * Vᵀ) * V := by rw [← hspec]
    _ = (Vᵀ * V) * Matrix.diagonal hA.eigenvalues * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal hA.eigenvalues := by rw [hV1, Matrix.one_mul, Matrix.mul_one]

private lemma spectral_diag_gram {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hX : (Xᴴ * X).IsHermitian) :
    (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)ᵀ * (Xᵀ * X) *
      (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ) =
      Matrix.diagonal hX.eigenvalues := by
  have heq : Xᵀ = Xᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial X).symm
  calc (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)ᵀ * (Xᵀ * X) *
        (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)
      = (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)ᵀ * (Xᴴ * X) *
        (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ) := by rw [heq]
    _ = Matrix.diagonal hX.eigenvalues := spectral_diag_real hX

private lemma frobInner_eq_sum_col_dot {n₁ n₂ : ℕ}
    (X Z : Matrix (Fin n₁) (Fin n₂) ℝ) (V : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hV : V * Vᵀ = 1) :
    frobInner X Z = ∑ i : Fin n₂, vecInner (fun r => (X * V) r i) (fun r => (Z * V) r i) := by
  rw [frobInner_eq_trace]
  have htr : (Xᵀ * Z).trace = ((X * V)ᵀ * (Z * V)).trace := by
    calc (Xᵀ * Z).trace = (Xᵀ * Z * 1).trace := by rw [Matrix.mul_one]
      _ = (Xᵀ * Z * (V * Vᵀ)).trace := by rw [hV]
      _ = ((Xᵀ * Z * V) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (Xᵀ * Z * V)).trace := Matrix.trace_mul_comm _ _
      _ = ((X * V)ᵀ * (Z * V)).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, vecInner]

private lemma vecNormSq_orth_mulVec {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) (v : Fin n → ℝ) :
    vecNormSq (Vᵀ *ᵥ v) = vecNormSq v := by
  unfold vecNormSq vecInner
  change dotProduct (Vᵀ *ᵥ v) (Vᵀ *ᵥ v) = dotProduct v v
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hV,
    Matrix.one_mulVec]

private lemma vecNormSq_col_orth {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (hV : Vᵀ * V = 1) (i : Fin n) :
    vecNormSq (fun r => V r i) = 1 := by
  have h := congrFun (congrFun hV i) i
  simpa [vecNormSq, vecInner, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

private lemma frobInner_le_nuclearNorm_of_opNorm_le_one {n₁ n₂ : ℕ}
    (X Z : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hZ : ∀ v : Fin n₂ → ℝ, vecNormSq (Z *ᵥ v) ≤ vecNormSq v) :
    frobInner X Z ≤ nuclearNorm X := by
  have hX : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  let V : Matrix (Fin n₂) (Fin n₂) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)
  have hV1 : V * Vᵀ = 1 := eig_unitary_mul_transpose hX
  have hV2 : Vᵀ * V = 1 := eig_transpose_mul_unitary hX
  have hdiag : Vᵀ * (Xᵀ * X) * V = Matrix.diagonal hX.eigenvalues := spectral_diag_gram X hX
  rw [frobInner_eq_sum_col_dot X Z V hV1]
  unfold nuclearNorm
  refine Finset.sum_le_sum fun i _ => ?_
  have hcolX : vecNormSq (fun r => (X * V) r i) = hX.eigenvalues i := by
    have hi := congrFun (congrFun hdiag i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    rw [← hi]
    have hmul : (Vᵀ * (Xᵀ * X) * V) i i = ((X * V)ᵀ * (X * V)) i i := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul]
    simp only [vecNormSq, vecInner, Matrix.mul_apply, Matrix.transpose_apply]
  have hcolZ : vecNormSq (fun r => (Z * V) r i) ≤ 1 := by
    have heq : (fun r => (Z * V) r i) = Z *ᵥ (fun r => V r i) := by
      ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (hZ (fun r => V r i)).trans (le_of_eq (vecNormSq_col_orth V hV2 i))
  have hnormX : vecNorm (fun r => (X * V) r i) = Real.sqrt (hX.eigenvalues i) := by
    unfold vecNorm; rw [hcolX]
  have hnormZ : vecNorm (fun r => (Z * V) r i) ≤ 1 := by
    unfold vecNorm
    calc Real.sqrt (vecNormSq (fun r => (Z * V) r i)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hcolZ
      _ = 1 := Real.sqrt_one
  calc vecInner (fun r => (X * V) r i) (fun r => (Z * V) r i)
      ≤ vecNorm (fun r => (X * V) r i) * vecNorm (fun r => (Z * V) r i) :=
        vecInner_le_mul_vecNorm _ _
    _ ≤ Real.sqrt (hX.eigenvalues i) * 1 := by
        rw [hnormX]
        exact mul_le_mul_of_nonneg_left hnormZ (Real.sqrt_nonneg _)
    _ = Real.sqrt (hX.eigenvalues i) := mul_one _

private lemma exists_dual_nuclearNorm {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ∃ U : Matrix (Fin n₁) (Fin n₂) ℝ,
      (∀ v : Fin n₂ → ℝ, vecNormSq (U *ᵥ v) ≤ vecNormSq v) ∧
      frobInner X U = nuclearNorm X := by
  have hX : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  let V : Matrix (Fin n₂) (Fin n₂) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)
  have hV1 : V * Vᵀ = 1 := eig_unitary_mul_transpose hX
  have hV2 : Vᵀ * V = 1 := eig_transpose_mul_unitary hX
  have hdiag : Vᵀ * (Xᵀ * X) * V = Matrix.diagonal hX.eigenvalues := spectral_diag_gram X hX
  set d : Fin n₂ → ℝ := fun i =>
    let σ := Real.sqrt (hX.eigenvalues i)
    if 0 < σ then σ⁻¹ else 0
  set U : Matrix (Fin n₁) (Fin n₂) ℝ := X * (V * Matrix.diagonal d * Vᵀ)
  refine ⟨U, ?_, ?_⟩
  · intro v
    have hUtU : Uᵀ * U = V * Matrix.diagonal (fun i => (d i) ^ 2 * hX.eigenvalues i) * Vᵀ := by
      have h1 : Uᵀ * U = V * (Matrix.diagonal d * (Vᵀ * (Xᵀ * X) * V) * Matrix.diagonal d) * Vᵀ := by
        simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      rw [h1, hdiag]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.mul_diagonal]; ring
      · simp [Matrix.mul_diagonal, hij]
    have hquad : vecNormSq (U *ᵥ v) =
        ∑ i : Fin n₂, ((d i) ^ 2 * hX.eigenvalues i) * ((Vᵀ *ᵥ v) i) ^ 2 := by
      unfold vecNormSq vecInner
      change dotProduct (U *ᵥ v) (U *ᵥ v) = _
      have hvecU : (U *ᵥ v) ᵥ* U = Uᵀ *ᵥ (U *ᵥ v) := by
        simpa [Matrix.transpose_transpose] using Matrix.vecMul_transpose Uᵀ (U *ᵥ v)
      rw [Matrix.dotProduct_mulVec, hvecU, Matrix.mulVec_mulVec, hUtU, dotProduct_comm]
      have hvecV : v ᵥ* V = Vᵀ *ᵥ v := by
        simpa [Matrix.transpose_transpose] using Matrix.vecMul_transpose Vᵀ v
      have : dotProduct v ((V * Matrix.diagonal (fun i => (d i) ^ 2 * hX.eigenvalues i) * Vᵀ) *ᵥ v) =
          dotProduct (Vᵀ *ᵥ v) (Matrix.diagonal (fun i => (d i) ^ 2 * hX.eigenvalues i) *ᵥ (Vᵀ *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, hvecV]
      rw [this]
      simp [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hquad, ← vecNormSq_orth_mulVec V hV1 v]
    unfold vecNormSq vecInner
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn : 0 ≤ hX.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg X i
    have hcoeff : (d i) ^ 2 * hX.eigenvalues i ≤ 1 := by
      dsimp only [d]
      set σ := Real.sqrt (hX.eigenvalues i)
      have hσ2 : σ ^ 2 = hX.eigenvalues i := Real.sq_sqrt hnn
      split_ifs with hpos
      · rw [← hσ2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
      · simp
    nlinarith [sq_nonneg ((Vᵀ *ᵥ v) i)]
  · rw [frobInner_eq_trace]
    have hXtU : Xᵀ * U = V * Matrix.diagonal (fun i => hX.eigenvalues i * d i) * Vᵀ := by
      have h1 : Xᵀ * U = (V * Vᵀ) * Xᵀ * X * (V * Matrix.diagonal d * Vᵀ) := by
        rw [hV1, Matrix.one_mul]; simp only [U, Matrix.mul_assoc]
      have h2 : (V * Vᵀ) * Xᵀ * X * (V * Matrix.diagonal d * Vᵀ) =
          V * ((Vᵀ * (Xᵀ * X) * V) * Matrix.diagonal d) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      rw [h1, h2, hdiag]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.mul_diagonal]
      · simp [Matrix.mul_diagonal, hij]
    rw [hXtU, Matrix.trace_mul_cycle, hV2, Matrix.one_mul, Matrix.trace_diagonal]
    unfold nuclearNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ hX.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg X i
    dsimp only [d]
    set σ := Real.sqrt (hX.eigenvalues i)
    have hσ2 : σ ^ 2 = hX.eigenvalues i := Real.sq_sqrt hnn
    split_ifs with hpos
    · rw [← hσ2, sq, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    · have h0 : σ = 0 := le_antisymm (not_lt.mp hpos) (Real.sqrt_nonneg _)
      simp [h0]

private lemma nuclearNorm_nonneg {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ nuclearNorm X :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma nuclearNorm_add_le {n₁ n₂ : ℕ} (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    nuclearNorm (X + Y) ≤ nuclearNorm X + nuclearNorm Y := by
  obtain ⟨U, hUop, hUeq⟩ := exists_dual_nuclearNorm (X + Y)
  rw [← hUeq, frobInner_add_left]
  exact add_le_add (frobInner_le_nuclearNorm_of_opNorm_le_one X U hUop)
    (frobInner_le_nuclearNorm_of_opNorm_le_one Y U hUop)

private lemma nuclearNorm_smul_nonneg {n₁ n₂ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    nuclearNorm (c • X) = c * nuclearNorm X := by
  apply le_antisymm
  · obtain ⟨U, hUop, hUeq⟩ := exists_dual_nuclearNorm (c • X)
    rw [← hUeq, frobInner_smul_left]
    exact mul_le_mul_of_nonneg_left (frobInner_le_nuclearNorm_of_opNorm_le_one X U hUop) hc
  · obtain ⟨U, hUop, hUeq⟩ := exists_dual_nuclearNorm X
    rw [← hUeq, ← frobInner_smul_left]
    exact frobInner_le_nuclearNorm_of_opNorm_le_one (c • X) U hUop

private lemma nuclearNorm_neg {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    nuclearNorm (-X) = nuclearNorm X := by
  have h : ∀ A B : Matrix (Fin n₁) (Fin n₂) ℝ, B = -A → nuclearNorm B ≤ nuclearNorm A := by
    intro A B hBA
    obtain ⟨U, hUop, hUeq⟩ := exists_dual_nuclearNorm B
    have hUneg : ∀ v : Fin n₂ → ℝ, vecNormSq ((-U) *ᵥ v) ≤ vecNormSq v := by
      intro v
      have : (-U) *ᵥ v = -(U *ᵥ v) := by ext r; simp [Matrix.mulVec, dotProduct]
      rw [this]
      simpa [vecNormSq, vecInner] using hUop v
    have hinner : frobInner B U = frobInner A (-U) := by
      subst hBA; simp [frobInner]
    rw [← hUeq, hinner]
    exact frobInner_le_nuclearNorm_of_opNorm_le_one A (-U) hUneg
  exact le_antisymm (h X (-X) rfl) (h (-X) X (neg_neg X).symm)

private lemma convexOn_nuclearNorm (n₁ n₂ : ℕ) :
    ConvexOn ℝ Set.univ (nuclearNorm (n₁ := n₁) (n₂ := n₂)) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ => ?_⟩
  calc nuclearNorm (a • X + b • Y)
      ≤ nuclearNorm (a • X) + nuclearNorm (b • Y) := nuclearNorm_add_le _ _
    _ = a * nuclearNorm X + b * nuclearNorm Y := by
        rw [nuclearNorm_smul_nonneg ha, nuclearNorm_smul_nonneg hb]

private lemma nuclearNorm_le_sqrt_mul_frobNorm {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    nuclearNorm X ≤ Real.sqrt (n₂ : ℝ) * frobNorm X := by
  set hX := Matrix.isHermitian_conjTranspose_mul_self X
  have htr : ∑ i : Fin n₂, hX.eigenvalues i = frobNormSq X := by
    have hV2 : (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)ᵀ *
        (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ) = 1 :=
      eig_transpose_mul_unitary hX
    have hV1 : (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ) *
        (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)ᵀ = 1 :=
      eig_unitary_mul_transpose hX
    have hdiag : (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)ᵀ * (Xᵀ * X) *
        (hX.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ) = Matrix.diagonal hX.eigenvalues := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using spectral_diag_real hX
    rw [← Matrix.trace_diagonal, ← hdiag, Matrix.trace_mul_cycle, hV1, Matrix.one_mul,
      ← frobInner_eq_trace, frobNormSq]
  have hcs : (nuclearNorm X) ^ 2 ≤ (n₂ : ℝ) * frobNormSq X := by
    unfold nuclearNorm
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n₂))
      (fun _ => (1 : ℝ)) (fun i => Real.sqrt (hX.eigenvalues i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    have h2 : ∑ i : Fin n₂, (Real.sqrt (hX.eigenvalues i)) ^ 2 = frobNormSq X := by
      rw [← htr]
      refine Finset.sum_congr rfl fun i _ =>
        Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg X i)
    rwa [h2] at h1
  calc nuclearNorm X
      = Real.sqrt ((nuclearNorm X) ^ 2) := (Real.sqrt_sq (nuclearNorm_nonneg X)).symm
    _ ≤ Real.sqrt ((n₂ : ℝ) * frobNormSq X) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (n₂ : ℝ) * frobNorm X := Real.sqrt_mul (Nat.cast_nonneg n₂) _

private lemma continuous_frobNormSq (n₁ n₂ : ℕ) :
    Continuous (frobNormSq (n₁ := n₁) (n₂ := n₂)) := by
  unfold frobNormSq frobInner
  fun_prop

private lemma continuous_frobNorm (n₁ n₂ : ℕ) :
    Continuous (frobNorm (n₁ := n₁) (n₂ := n₂)) :=
  (continuous_frobNormSq n₁ n₂).sqrt

private lemma continuous_nuclearNorm (n₁ n₂ : ℕ) :
    Continuous (nuclearNorm (n₁ := n₁) (n₂ := n₂)) := by
  rw [continuous_iff_continuousAt]
  intro X
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous (fun Y : Matrix (Fin n₁) (Fin n₂) ℝ =>
      Real.sqrt (n₂ : ℝ) * frobNorm (Y - X)) :=
    continuous_const.mul ((continuous_frobNorm n₁ n₂).comp (continuous_id.sub continuous_const))
  have h0 : Real.sqrt (n₂ : ℝ) * frobNorm (X - X) < ε := by
    simpa [sub_self, frobNorm, frobNormSq, frobInner] using hε
  have hopen : IsOpen {Y : Matrix (Fin n₁) (Fin n₂) ℝ | Real.sqrt (n₂ : ℝ) * frobNorm (Y - X) < ε} :=
    isOpen_lt hcont continuous_const
  filter_upwards [hopen.mem_nhds h0] with Y hY
  rw [Real.dist_eq]
  have hsub : |nuclearNorm Y - nuclearNorm X| ≤ nuclearNorm (Y - X) := by
    rw [abs_le]
    constructor
    · have h1 : nuclearNorm X ≤ nuclearNorm Y + nuclearNorm (X - Y) := by
        simpa [add_sub_cancel] using nuclearNorm_add_le Y (X - Y)
      have h2 : nuclearNorm (X - Y) = nuclearNorm (Y - X) := by
        rw [← neg_sub Y X, nuclearNorm_neg]
      linarith
    · have h1 : nuclearNorm Y ≤ nuclearNorm X + nuclearNorm (Y - X) := by
        simpa [add_sub_cancel] using nuclearNorm_add_le X (Y - X)
      linarith
  exact lt_of_le_of_lt (hsub.trans (nuclearNorm_le_sqrt_mul_frobNorm (Y - X))) hY

private lemma continuous_fTau {n₁ n₂ : ℕ} (τ : ℝ) :
    Continuous (fTau (n₁ := n₁) (n₂ := n₂) τ) :=
  (continuous_const.mul (continuous_nuclearNorm n₁ n₂)).add
    (continuous_const.mul (continuous_frobNormSq n₁ n₂))

private def frobBox {n₁ n₂ : ℕ} (R : ℝ) : Set (Matrix (Fin n₁) (Fin n₂) ℝ) :=
  Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R

private lemma isCompact_frobBox {n₁ n₂ : ℕ} (R : ℝ) :
    IsCompact (frobBox (n₁ := n₁) (n₂ := n₂) R) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

private lemma isClosed_frobBox {n₁ n₂ : ℕ} (R : ℝ) :
    IsClosed (frobBox (n₁ := n₁) (n₂ := n₂) R) :=
  (isCompact_frobBox R).isClosed

private lemma entry_sq_le_frobNormSq {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ)
    (i : Fin n₁) (j : Fin n₂) :
    (X i j) ^ 2 ≤ frobNormSq X := by
  unfold frobNormSq frobInner
  have h1 : (X i j) ^ 2 ≤ ∑ b : Fin n₂, X i b * X i b := by
    simpa [sq] using Finset.single_le_sum (f := fun b => X i b * X i b)
      (fun b _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ b : Fin n₂, X i b * X i b) ≤
      ∑ a : Fin n₁, ∑ b : Fin n₂, X a b * X a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact h1.trans h2

private lemma mem_frobBox_of_frobNormSq_le {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    {R : ℝ} (hR : 0 ≤ R) (h : frobNormSq X ≤ R ^ 2) :
    X ∈ frobBox R := by
  intro i _ j _
  have hij : (X i j) ^ 2 ≤ R ^ 2 := (entry_sq_le_frobNormSq X i j).trans h
  have habs : |X i j| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt hij
  exact abs_le.mp habs

private lemma frobNormSq_gt_of_not_mem_frobBox {n₁ n₂ : ℕ} {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    {R : ℝ} (hR : 0 ≤ R) (h : X ∉ frobBox R) :
    R ^ 2 < frobNormSq X := by
  by_contra hle
  push Not at hle
  exact h (mem_frobBox_of_frobNormSq_le hR hle)

-- ============================================================================
-- Part 5: Proof of Theorem 2.1 (claim_1)
-- ============================================================================

private lemma svtOp_zero {n₁ n₂ : ℕ} (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    svtOp 0 Y = Y := by
  have hY : (Yᴴ * Y).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Y
  let V : Matrix (Fin n₂) (Fin n₂) ℝ := (hY.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)
  have hV1 : V * Vᵀ = 1 := eig_unitary_mul_transpose hY
  have hdiag : Vᵀ * (Yᵀ * Y) * V = Matrix.diagonal hY.eigenvalues := spectral_diag_gram Y hY
  set g : Fin n₂ → ℝ := fun i =>
    let σ := Real.sqrt (hY.eigenvalues i)
    if 0 < σ then (σ - 0) / σ else 0
  have hdiff : frobNormSq (svtOp 0 Y - Y) = 0 := by
    have heq : svtOp 0 Y - Y = Y * (V * Matrix.diagonal (fun i => g i - 1) * Vᵀ) := by
      have h1 : Y = Y * (V * Matrix.diagonal (fun _ => (1 : ℝ)) * Vᵀ) := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hV1, Matrix.mul_one]
      have hsvt : svtOp 0 Y = Y * (V * Matrix.diagonal g * Vᵀ) := by
        dsimp only [svtOp, V, g]
      rw [hsvt]
      conv_lhs => rhs; rw [h1]
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul]
      have hdiag_sub : Matrix.diagonal g - Matrix.diagonal (fun _ => (1 : ℝ)) =
          Matrix.diagonal (fun i => g i - 1) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag_sub]
    rw [heq, frobNormSq, frobInner_eq_trace]
    have hprod : (Y * (V * Matrix.diagonal (fun i => g i - 1) * Vᵀ))ᵀ *
        (Y * (V * Matrix.diagonal (fun i => g i - 1) * Vᵀ)) =
        V * Matrix.diagonal (fun i => (g i - 1) ^ 2 * hY.eigenvalues i) * Vᵀ := by
      have h1 : (Y * (V * Matrix.diagonal (fun i => g i - 1) * Vᵀ))ᵀ *
          (Y * (V * Matrix.diagonal (fun i => g i - 1) * Vᵀ)) =
          V * (Matrix.diagonal (fun i => g i - 1) * (Vᵀ * (Yᵀ * Y) * V) *
            Matrix.diagonal (fun i => g i - 1)) * Vᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      rw [h1, hdiag]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.mul_diagonal]; ring
      · simp [Matrix.mul_diagonal, hij]
    rw [hprod, Matrix.trace_mul_cycle, eig_transpose_mul_unitary hY, Matrix.one_mul,
      Matrix.trace_diagonal]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnn : 0 ≤ hY.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg Y i
    dsimp only [g]
    split_ifs with hpos
    · rw [sub_zero, div_self hpos.ne', sub_self, zero_pow (by norm_num), zero_mul]
    · have h0 : Real.sqrt (hY.eigenvalues i) = 0 :=
        le_antisymm (not_lt.mp hpos) (Real.sqrt_nonneg _)
      have hev0 : hY.eigenvalues i = 0 := by
        rw [← Real.sq_sqrt hnn, h0, zero_pow (by norm_num)]
      rw [hev0, mul_zero]
  exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hdiff)

private lemma svtOp_prox_ineq {n₁ n₂ : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (Y X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (1 / 2) * frobNormSq (svtOp τ Y - Y) + τ * nuclearNorm (svtOp τ Y) +
        (1 / 2) * frobNormSq (X - svtOp τ Y) ≤
      (1 / 2) * frobNormSq (X - Y) + τ * nuclearNorm X := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    rw [svtOp_zero Y]
    simp [frobNormSq, frobInner]
  have hτpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
  set X₀ := svtOp τ Y
  have hY : (Yᴴ * Y).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Y
  let V : Matrix (Fin n₂) (Fin n₂) ℝ := (hY.eigenvectorUnitary : Matrix (Fin n₂) (Fin n₂) ℝ)
  have hV1 : V * Vᵀ = 1 := eig_unitary_mul_transpose hY
  have hV2 : Vᵀ * V = 1 := eig_transpose_mul_unitary hY
  have hdiag : Vᵀ * (Yᵀ * Y) * V = Matrix.diagonal hY.eigenvalues := spectral_diag_gram Y hY
  set σ : Fin n₂ → ℝ := fun i => Real.sqrt (hY.eigenvalues i)
  set g : Fin n₂ → ℝ := fun i => if τ < σ i then (σ i - τ) / σ i else 0
  set c : Fin n₂ → ℝ := fun i => if τ < σ i then (σ i)⁻¹ else τ⁻¹
  have hX₀_def : X₀ = Y * (V * Matrix.diagonal g * Vᵀ) := by
    dsimp only [X₀, svtOp, V, g, σ]
  set Z₀ : Matrix (Fin n₁) (Fin n₂) ℝ := τ⁻¹ • (Y - X₀)
  have hZ₀_eq : Z₀ = Y * (V * Matrix.diagonal c * Vᵀ) := by
    have hY_id : Y = Y * (V * Matrix.diagonal (fun _ => (1 : ℝ)) * Vᵀ) := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hV1, Matrix.mul_one]
    have hsub : Y - X₀ = Y * (V * Matrix.diagonal (fun i => 1 - g i) * Vᵀ) := by
      conv_lhs => lhs; rw [hY_id]
      rw [hX₀_def]
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul]
      have hdiag_sub : Matrix.diagonal (fun _ => (1 : ℝ)) - Matrix.diagonal g =
          Matrix.diagonal (fun i => 1 - g i) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag_sub]
    rw [show Z₀ = τ⁻¹ • (Y - X₀) from rfl, hsub, ← Matrix.mul_smul, ← Matrix.smul_mul,
      ← Matrix.mul_smul]
    have hdiag_smul : τ⁻¹ • Matrix.diagonal (fun i => 1 - g i) = Matrix.diagonal c := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, c, g]
        split_ifs with hlt
        · have hσpos : 0 < σ i := hτpos.trans hlt
          field_simp [hτpos.ne', hσpos.ne']
          ring
        · ring
      · simp [hij]
    rw [hdiag_smul]
  have hZ₀_op : ∀ v : Fin n₂ → ℝ, vecNormSq (Z₀ *ᵥ v) ≤ vecNormSq v := by
    intro v
    have hZtZ : Z₀ᵀ * Z₀ = V * Matrix.diagonal (fun i => (c i) ^ 2 * hY.eigenvalues i) * Vᵀ := by
      have h1 : Z₀ᵀ * Z₀ =
          V * (Matrix.diagonal c * (Vᵀ * (Yᵀ * Y) * V) * Matrix.diagonal c) * Vᵀ := by
        simp only [hZ₀_eq, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [h1, hdiag]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.mul_diagonal]; ring
      · simp [Matrix.mul_diagonal, hij]
    have hquad : vecNormSq (Z₀ *ᵥ v) =
        ∑ i : Fin n₂, ((c i) ^ 2 * hY.eigenvalues i) * ((Vᵀ *ᵥ v) i) ^ 2 := by
      unfold vecNormSq vecInner
      change dotProduct (Z₀ *ᵥ v) (Z₀ *ᵥ v) = _
      have hvecZ : (Z₀ *ᵥ v) ᵥ* Z₀ = Z₀ᵀ *ᵥ (Z₀ *ᵥ v) := by
        simpa [Matrix.transpose_transpose] using Matrix.vecMul_transpose Z₀ᵀ (Z₀ *ᵥ v)
      rw [Matrix.dotProduct_mulVec, hvecZ, Matrix.mulVec_mulVec, hZtZ, dotProduct_comm]
      have hvecV : v ᵥ* V = Vᵀ *ᵥ v := by
        simpa [Matrix.transpose_transpose] using Matrix.vecMul_transpose Vᵀ v
      have : dotProduct v ((V * Matrix.diagonal (fun i => (c i) ^ 2 * hY.eigenvalues i) * Vᵀ) *ᵥ v) =
          dotProduct (Vᵀ *ᵥ v) (Matrix.diagonal (fun i => (c i) ^ 2 * hY.eigenvalues i) *ᵥ (Vᵀ *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, hvecV]
      rw [this]
      simp [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hquad, ← vecNormSq_orth_mulVec V hV1 v]
    unfold vecNormSq vecInner
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn : 0 ≤ hY.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg Y i
    have hcoeff : (c i) ^ 2 * hY.eigenvalues i ≤ 1 := by
      dsimp only [c]
      split_ifs with hlt
      · have hσpos : 0 < σ i := hτpos.trans hlt
        rw [inv_pow, ← Real.sq_sqrt hnn]
        change ((σ i) ^ 2)⁻¹ * (σ i) ^ 2 ≤ 1
        rw [inv_mul_cancel₀ (pow_ne_zero 2 hσpos.ne')]
      · have hle : σ i ≤ τ := not_lt.mp hlt
        have hσnn : 0 ≤ σ i := Real.sqrt_nonneg _
        rw [inv_pow, ← Real.sq_sqrt hnn]
        change (τ ^ 2)⁻¹ * (σ i) ^ 2 ≤ 1
        rw [inv_mul_le_iff₀ (pow_pos hτpos 2), mul_one]
        nlinarith
    nlinarith [sq_nonneg ((Vᵀ *ᵥ v) i)]
  have hZ₀_inner : frobInner X₀ Z₀ = ∑ i : Fin n₂, max (σ i - τ) 0 := by
    rw [frobInner_eq_trace]
    have hprod : X₀ᵀ * Z₀ = V * Matrix.diagonal (fun i => g i * hY.eigenvalues i * c i) * Vᵀ := by
      have h1 : X₀ᵀ * Z₀ =
          V * (Matrix.diagonal g * (Vᵀ * (Yᵀ * Y) * V) * Matrix.diagonal c) * Vᵀ := by
        simp only [hX₀_def, hZ₀_eq, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [h1, hdiag]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.mul_diagonal]
      · simp [Matrix.mul_diagonal, hij]
    rw [hprod, Matrix.trace_mul_cycle, hV2, Matrix.one_mul, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ hY.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg Y i
    dsimp only [g, c]
    split_ifs with hlt
    · have hσpos : 0 < σ i := hτpos.trans hlt
      rw [max_eq_left (by linarith), ← Real.sq_sqrt hnn]
      change (σ i - τ) / σ i * (σ i) ^ 2 * (σ i)⁻¹ = σ i - τ
      field_simp [hσpos.ne']
    · rw [max_eq_right (by linarith)]; ring
  have hX₀_nuc : nuclearNorm X₀ = ∑ i : Fin n₂, max (σ i - τ) 0 := by
    have hX₀ : (X₀ᴴ * X₀).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X₀
    have hX₀tX₀ : X₀ᵀ * X₀ = V * Matrix.diagonal (fun i => (max (σ i - τ) 0) ^ 2) * Vᵀ := by
      have h1 : X₀ᵀ * X₀ =
          V * (Matrix.diagonal g * (Vᵀ * (Yᵀ * Y) * V) * Matrix.diagonal g) * Vᵀ := by
        simp only [hX₀_def, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [h1, hdiag]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
        have hnn : 0 ≤ hY.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg Y i
        dsimp only [g]
        split_ifs with hlt
        · have hσpos : 0 < σ i := hτpos.trans hlt
          rw [max_eq_left (by linarith), ← Real.sq_sqrt hnn]
          change (σ i - τ) / σ i * (σ i) ^ 2 * ((σ i - τ) / σ i) = (σ i - τ) ^ 2
          field_simp [hσpos.ne']
        · rw [max_eq_right (by linarith)]; ring
      · simp [Matrix.mul_diagonal, hij]
    have hcp : (X₀ᵀ * X₀).charpoly =
        (Matrix.diagonal (fun i => (max (σ i - τ) 0) ^ 2)).charpoly := by
      rw [hX₀tX₀, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV2, Matrix.one_mul]
    have hroots : Multiset.map hX₀.eigenvalues Finset.univ.val =
        Multiset.map (fun i => (max (σ i - τ) 0) ^ 2) Finset.univ.val := by
      generalize (fun i => (max (σ i - τ) 0) ^ 2) = f at hcp ⊢
      have h1 : (X₀ᵀ * X₀).charpoly.roots = Multiset.map hX₀.eigenvalues Finset.univ.val := by
        have h := hX₀.roots_charpoly_eq_eigenvalues
        rw [RCLike.ofReal_real_eq_id, Function.id_comp] at h
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
      rw [← h1, hcp, Matrix.charpoly_diagonal]
      rw [Polynomial.roots_prod]
      · simp [Polynomial.roots_X_sub_C]
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have hsum := congrArg (fun s => (Multiset.map Real.sqrt s).sum) hroots
    simp only [Multiset.map_map, Function.comp_apply] at hsum
    change ∑ i : Fin n₂, Real.sqrt (hX₀.eigenvalues i) =
        ∑ i : Fin n₂, Real.sqrt ((max (σ i - τ) 0) ^ 2) at hsum
    rw [nuclearNorm, hsum]
    refine Finset.sum_congr rfl fun i _ => Real.sqrt_sq (le_max_right _ _)
  have hsubg : τ * nuclearNorm X₀ + frobInner (Y - X₀) (X - X₀) ≤ τ * nuclearNorm X := by
    have hvn : frobInner X Z₀ ≤ nuclearNorm X :=
      frobInner_le_nuclearNorm_of_opNorm_le_one X Z₀ hZ₀_op
    have h1 : frobInner Z₀ (X - X₀) ≤ nuclearNorm X - nuclearNorm X₀ := by
      rw [frobInner_sub_right, frobInner_comm Z₀ X, frobInner_comm Z₀ X₀, hZ₀_inner, hX₀_nuc]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hτpos.le
    have h3 : τ * frobInner Z₀ (X - X₀) = frobInner (Y - X₀) (X - X₀) := by
      rw [← frobInner_smul_left]
      change frobInner (τ • (τ⁻¹ • (Y - X₀))) (X - X₀) = frobInner (Y - X₀) (X - X₀)
      rw [smul_smul, mul_inv_cancel₀ hτpos.ne', one_smul]
    linarith
  have hquad : frobNormSq (X - Y) =
      frobNormSq (X₀ - Y) + 2 * frobInner (X₀ - Y) (X - X₀) + frobNormSq (X - X₀) := by
    have : X - Y = (X₀ - Y) + (X - X₀) := by abel
    rw [this, frobNormSq_add]
  have hneg : frobInner (X₀ - Y) (X - X₀) = -frobInner (Y - X₀) (X - X₀) := by
    rw [← neg_sub Y X₀, ← neg_one_smul ℝ (Y - X₀), frobInner_smul_left]; ring
  linarith

private lemma svtOp_subgrad_fTau {n₁ n₂ : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Subgrad (fTau τ) (svtOp τ Y) Y := by
  intro W
  have h := svtOp_prox_ineq hτ Y W
  unfold fTau
  have h1 : frobNormSq (svtOp τ Y - Y) =
      frobNormSq (svtOp τ Y) - 2 * frobInner (svtOp τ Y) Y + frobNormSq Y := frobNormSq_sub _ _
  have h2 : frobNormSq (W - Y) =
      frobNormSq W - 2 * frobInner W Y + frobNormSq Y := frobNormSq_sub _ _
  have h3 : frobInner Y (W - svtOp τ Y) = frobInner W Y - frobInner (svtOp τ Y) Y := by
    rw [frobInner_sub_right, frobInner_comm Y W, frobInner_comm Y (svtOp τ Y)]
  have h4 : 0 ≤ frobNormSq (W - svtOp τ Y) := frobNormSq_nonneg _
  linarith

theorem prove_claim_1 : claim_1 := by
  intro n₁ n₂ τ Y hτ
  refine ⟨fun X => ?_, fun X hX => ?_⟩
  · have h := svtOp_prox_ineq hτ Y X
    have hnn : 0 ≤ frobNormSq (X - svtOp τ Y) := frobNormSq_nonneg _
    linarith
  · have h1 := svtOp_prox_ineq hτ Y X
    have h2 := hX (svtOp τ Y)
    have h0 : frobNormSq (X - svtOp τ Y) ≤ 0 := by linarith
    have heq0 : frobNormSq (X - svtOp τ Y) = 0 := le_antisymm h0 (frobNormSq_nonneg _)
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp heq0)

-- ============================================================================
-- Part 6: Proof of Theorem 3.1 (claim_2)
-- ============================================================================

theorem prove_claim_2 : claim_2 := by
  intro n₁ n₂ m f hf_conv hf_lsc X_star X_inf hX_star hX_inf
  rcases hX_inf with ⟨hinf_feas, hinf_nuc, hinf_frob⟩
  have hbound : ∀ τ > 0, frobNormSq (X_star τ) ≤ frobNormSq X_inf := by
    intro τ hτ
    have hopt := (hX_star τ hτ).2 X_inf hinf_feas
    have hnuc := hinf_nuc (X_star τ) (hX_star τ hτ).1
    unfold fTau at hopt
    nlinarith
  have hnuc_upper : ∀ τ > 0,
      nuclearNorm (X_star τ) ≤ nuclearNorm X_inf + (1 / (2 * τ)) * frobNormSq X_inf := by
    intro τ hτ
    have hopt := (hX_star τ hτ).2 X_inf hinf_feas
    unfold fTau at hopt
    have hnn : 0 ≤ frobNormSq (X_star τ) := frobNormSq_nonneg _
    have h1 : τ * nuclearNorm (X_star τ) ≤ τ * nuclearNorm X_inf + (1 / 2) * frobNormSq X_inf := by
      linarith
    have h2 := (le_div_iff₀ hτ).mpr (by linarith : nuclearNorm (X_star τ) * τ ≤
      τ * nuclearNorm X_inf + (1 / 2) * frobNormSq X_inf)
    have h3 : (τ * nuclearNorm X_inf + (1 / 2) * frobNormSq X_inf) / τ =
        nuclearNorm X_inf + (1 / (2 * τ)) * frobNormSq X_inf := by
      field_simp [hτ.ne']
    linarith
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hseq_ex : ∀ k : ℕ, ∃ τ : ℝ, (k : ℝ) + 1 ≤ τ ∧ ε ≤ frobNorm (X_star τ - X_inf) := by
    intro k
    obtain ⟨τ, hτge, hdist⟩ := hfreq ((k : ℝ) + 1)
    refine ⟨τ, hτge, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (frobNorm_nonneg _)] using hdist
  choose τseq hτge hεseq using hseq_ex
  have hτpos : ∀ k, 0 < τseq k := fun k => lt_of_lt_of_le (by positivity) (hτge k)
  let R : ℝ := Real.sqrt (frobNormSq X_inf)
  have hmem_ball : ∀ k, X_star (τseq k) ∈ frobBox R := fun k =>
    mem_frobBox_of_frobNormSq_le (Real.sqrt_nonneg _)
      ((hbound _ (hτpos k)).trans_eq (Real.sq_sqrt (frobNormSq_nonneg X_inf)).symm)
  have : FirstCountableTopology (Matrix (Fin n₁) (Fin n₂) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n₁ → Fin n₂ → ℝ))
  obtain ⟨X_c, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_frobBox R).tendsto_subseq hmem_ball
  have hXc_feas : ∀ i, f i X_c ≤ 0 := by
    intro i
    by_contra hgt
    push Not at hgt
    have hopen := (hf_lsc i X_c) 0 hgt
    have hev := hφ_lim.eventually hopen
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    have h1 := hN N (le_refl N)
    dsimp only [Function.comp_apply] at h1
    have h2 := (hX_star (τseq (φ N)) (hτpos (φ N))).1 i
    linarith
  have hτ_tendsto : Filter.Tendsto (fun k => τseq (φ k)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun k hk => ?_⟩
    have hφk : k ≤ φ k := hφ_mono.id_le k
    have : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans hφk
    linarith [hτge (φ k)]
  have hnuc_lim : Filter.Tendsto (fun k => nuclearNorm (X_star (τseq (φ k)))) Filter.atTop
      (nhds (nuclearNorm X_c)) :=
    (continuous_nuclearNorm n₁ n₂).continuousAt.tendsto.comp hφ_lim
  have hnuc_squeeze : Filter.Tendsto (fun k => nuclearNorm (X_star (τseq (φ k)))) Filter.atTop
      (nhds (nuclearNorm X_inf)) := by
    have htop : Filter.Tendsto
        (fun k => nuclearNorm X_inf + (1 / (2 * τseq (φ k))) * frobNormSq X_inf)
        Filter.atTop (nhds (nuclearNorm X_inf)) := by
      have hdiv : Filter.Tendsto (fun k => (1 : ℝ) / (2 * τseq (φ k))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num) hτ_tendsto)
      simpa using tendsto_const_nhds.add (hdiv.mul_const (frobNormSq X_inf))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun k => hinf_nuc _ (hX_star _ (hτpos (φ k))).1)
      (fun k => hnuc_upper _ (hτpos (φ k)))
  have hXc_nuc : nuclearNorm X_c = nuclearNorm X_inf :=
    tendsto_nhds_unique hnuc_lim hnuc_squeeze
  have hfrob_lim : Filter.Tendsto (fun k => frobNormSq (X_star (τseq (φ k)))) Filter.atTop
      (nhds (frobNormSq X_c)) :=
    (continuous_frobNormSq n₁ n₂).continuousAt.tendsto.comp hφ_lim
  have hXc_frob_le : frobNormSq X_c ≤ frobNormSq X_inf :=
    le_of_tendsto hfrob_lim (Filter.Eventually.of_forall fun k => hbound _ (hτpos (φ k)))
  have hXc_frob_ge : frobNormSq X_inf ≤ frobNormSq X_c := hinf_frob X_c hXc_feas hXc_nuc
  have hXc_eq : X_c = X_inf := by
    let M := (1 / 2 : ℝ) • X_c + (1 / 2 : ℝ) • X_inf
    have hM_feas : ∀ i, f i M ≤ 0 := by
      intro i
      have hconv := (hf_conv i).2 (Set.mem_univ X_c) (Set.mem_univ X_inf)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hc := hXc_feas i
      have hi := hinf_feas i
      dsimp only [M]; linarith
    have hM_nuc_le : nuclearNorm M ≤ nuclearNorm X_inf := by
      have hconv := (convexOn_nuclearNorm n₁ n₂).2 (Set.mem_univ X_c) (Set.mem_univ X_inf)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      dsimp only [M]; linarith
    have hM_nuc : nuclearNorm M = nuclearNorm X_inf :=
      le_antisymm hM_nuc_le (hinf_nuc M hM_feas)
    have hM_frob : frobNormSq X_inf ≤ frobNormSq M := hinf_frob M hM_feas hM_nuc
    have hpar : frobNormSq M + (1 / 4) * frobNormSq (X_c - X_inf) =
        (1 / 2) * frobNormSq X_c + (1 / 2) * frobNormSq X_inf := by
      dsimp only [M]
      rw [frobNormSq_add, frobNormSq_smul, frobNormSq_smul, frobInner_smul_left,
        frobInner_smul_right, frobNormSq_sub]
      ring
    have hzero : frobNormSq (X_c - X_inf) = 0 :=
      le_antisymm (by linarith) (frobNormSq_nonneg _)
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hzero)
  have hfn_lim : Filter.Tendsto (fun k => frobNorm (X_star (τseq (φ k)) - X_inf)) Filter.atTop
      (nhds 0) := by
    have hsub : Filter.Tendsto (fun k => X_star (τseq (φ k)) - X_inf) Filter.atTop (nhds 0) := by
      have h := hφ_lim.sub (tendsto_const_nhds (x := X_inf))
      simpa [hXc_eq] using h
    have hf0 : frobNorm (0 : Matrix (Fin n₁) (Fin n₂) ℝ) = 0 := by
      simp [frobNorm, frobNormSq, frobInner]
    have hcomp : Filter.Tendsto (fun k => frobNorm (X_star (τseq (φ k)) - X_inf)) Filter.atTop
        (nhds (frobNorm (0 : Matrix (Fin n₁) (Fin n₂) ℝ))) :=
      (continuous_frobNorm n₁ n₂).continuousAt.tendsto.comp hsub
    rwa [hf0] at hcomp
  have hge : ε ≤ 0 :=
    ge_of_tendsto hfn_lim (Filter.Eventually.of_forall fun k => hεseq (φ k))
  linarith

-- ============================================================================
-- Part 7: Proof of Lemma 4.1 (claim_3) & Lemma 4.3 (claim_5)
-- ============================================================================

private lemma subgrad_fTau_split {n₁ n₂ : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {X Z : Matrix (Fin n₁) (Fin n₂) ℝ} (hZ : Subgrad (fTau τ) X Z)
    (W : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner (Z - X) (W - X) ≤ τ * (nuclearNorm W - nuclearNorm X) := by
  have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 →
      frobInner (Z - X) (W - X) ≤
        τ * (nuclearNorm W - nuclearNorm X) + (t / 2) * frobNormSq (W - X) := by
    intro t ht ht1
    let Xt := (1 - t) • X + t • W
    have hXt_sub : Xt - X = t • (W - X) := by
      dsimp only [Xt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hsub := hZ Xt
    unfold fTau at hsub
    have hconv : nuclearNorm Xt ≤ (1 - t) * nuclearNorm X + t * nuclearNorm W :=
      (convexOn_nuclearNorm n₁ n₂).2 (Set.mem_univ X) (Set.mem_univ W)
        (by linarith) ht.le (by linarith)
    have hquad : frobNormSq Xt =
        frobNormSq X + 2 * t * frobInner X (W - X) + t ^ 2 * frobNormSq (W - X) := by
      have : Xt = X + t • (W - X) := by rw [← hXt_sub]; abel
      rw [this, frobNormSq_add, frobInner_smul_right, frobNormSq_smul]
      ring
    have hin : frobInner Z (Xt - X) = t * frobInner Z (W - X) := by
      rw [hXt_sub, frobInner_smul_right]
    have hcomb : t * frobInner (Z - X) (W - X) ≤
        t * (τ * (nuclearNorm W - nuclearNorm X) + (t / 2) * frobNormSq (W - X)) := by
      rw [frobInner_sub_left]
      nlinarith
    exact le_of_mul_le_mul_left hcomb ht
  by_contra hgt
  push Not at hgt
  set d := frobInner (Z - X) (W - X) - τ * (nuclearNorm W - nuclearNorm X)
  have hd : 0 < d := by linarith
  let t := min (1 : ℝ) (d / (frobNormSq (W - X) + 1))
  have htpos : 0 < t := lt_min (by norm_num) (div_pos hd (by linarith [frobNormSq_nonneg (W - X)]))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ d / (frobNormSq (W - X) + 1) := min_le_right _ _
  have h1 := hineq t htpos ht1
  have h2 : t * frobNormSq (W - X) ≤ d := by
    have := mul_le_mul_of_nonneg_right ht2 (by linarith [frobNormSq_nonneg (W - X)] :
      0 ≤ frobNormSq (W - X) + 1)
    rw [div_mul_cancel₀ _ (by linarith [frobNormSq_nonneg (W - X)])] at this
    nlinarith [htpos]
  linarith

theorem prove_claim_3 : claim_3 := by
  intro n₁ n₂ τ hτ X X' Z Z' hZ hZ'
  have h1 := subgrad_fTau_split hτ hZ X'
  have h2 := subgrad_fTau_split hτ hZ' X
  have hsum : frobInner (Z - X) (X' - X) + frobInner (Z' - X') (X - X') =
      frobNormSq (X - X') - frobInner (Z - Z') (X - X') := by
    have hneg : X' - X = -(X - X') := by abel
    rw [hneg, ← neg_one_smul ℝ (X - X'), frobInner_smul_right]
    unfold frobNormSq
    rw [frobInner_sub_left Z X, frobInner_sub_left Z' X', frobInner_sub_left Z Z',
      frobInner_sub_left X X']
    ring
  linarith

theorem prove_claim_5 : claim_5 := by
  intro n₁ n₂ m τ F X_star y_star hpd δ hδ
  rcases hpd with ⟨hy_nn, _, hy_max⟩
  ext i
  dsimp only [posPartVec]
  have hdual : ∀ y : Fin m → ℝ, (∀ j, 0 ≤ y j) → vecInner (y - y_star) (F X_star) ≤ 0 := by
    intro y hy
    have h := hy_max y hy
    unfold lagrangian at h
    rw [vecInner_sub_left]
    linarith
  have hFi_le : F X_star i ≤ 0 := by
    let y : Fin m → ℝ := fun j => if j = i then y_star i + 1 else y_star j
    have hy : ∀ j, 0 ≤ y j := fun j => by
      dsimp only [y]
      split_ifs
      · linarith [hy_nn i]
      · exact hy_nn j
    have h := hdual y hy
    have heq : vecInner (y - y_star) (F X_star) = F X_star i := by
      unfold vecInner
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hji; simp [y, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    linarith
  have hcomp : y_star i * F X_star i = 0 := by
    have hle : y_star i * F X_star i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hy_nn i) hFi_le
    let y : Fin m → ℝ := fun j => if j = i then 0 else y_star j
    have hy : ∀ j, 0 ≤ y j := fun j => by
      dsimp only [y]; split_ifs <;> [exact le_refl 0; exact hy_nn j]
    have h := hdual y hy
    have heq : vecInner (y - y_star) (F X_star) = -(y_star i * F X_star i) := by
      unfold vecInner
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hji; simp [y, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    linarith
  rcases mul_eq_zero.mp hcomp with h0 | h0
  · rw [h0, zero_add, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hδ.le hFi_le)]
  · rw [h0, mul_zero, add_zero, max_eq_left (hy_nn i)]

-- ============================================================================
-- Part 8: Shared Fejer Telescoping & Proof of Theorem 4.4 (claim_6)
-- ============================================================================

private lemma fejer_tendsto_zero {n₁ n₂ : ℕ}
    (X : ℕ → Matrix (Fin n₁) (Fin n₂) ℝ) (X_star : Matrix (Fin n₁) (Fin n₂) ℝ)
    (r : ℕ → ℝ) (β : ℝ) (hβ : 0 < β) (hr_nn : ∀ k, 0 ≤ r k)
    (hstep : ∀ k, r (k + 1) ≤ r k - β * frobNormSq (X k - X_star)) :
    Filter.Tendsto (fun k => frobNorm (X k - X_star)) Filter.atTop (nhds 0) := by
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, β * frobNormSq (X k - X_star) ≤ r 0 := by
    intro N
    have htel : ∑ k ∈ Finset.range N, (r k - r (k + 1)) = r 0 - r N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, β * frobNormSq (X k - X_star)
        ≤ ∑ k ∈ Finset.range N, (r k - r (k + 1)) :=
          Finset.sum_le_sum fun k _ => by linarith [hstep k]
      _ = r 0 - r N := htel
      _ ≤ r 0 := by linarith [hr_nn N]
  have hsummable : Summable (fun k => β * frobNormSq (X k - X_star)) :=
    summable_of_sum_range_le (fun k => mul_nonneg hβ.le (frobNormSq_nonneg _)) hsum_le
  have ht0 : Filter.Tendsto (fun k => β * frobNormSq (X k - X_star)) Filter.atTop (nhds 0) :=
    hsummable.tendsto_atTop_zero
  have hsq0 : Filter.Tendsto (fun k => frobNormSq (X k - X_star)) Filter.atTop (nhds 0) := by
    have := ht0.const_mul β⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hβ.ne'] using this
  simpa [frobNorm] using hsq0.sqrt

private lemma min_convex_add_half_frob_ineq {n₁ n₂ : ℕ}
    (g : Matrix (Fin n₁) (Fin n₂) ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g)
    {X₀ : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hmin : ∀ W, g X₀ + (1 / 2) * frobNormSq X₀ ≤ g W + (1 / 2) * frobNormSq W)
    (W : Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ g W - g X₀ + frobInner X₀ (W - X₀) := by
  have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ g W - g X₀ + frobInner X₀ (W - X₀) + (t / 2) * frobNormSq (W - X₀) := by
    intro t ht ht1
    let Xt := (1 - t) • X₀ + t • W
    have hXt_sub : Xt - X₀ = t • (W - X₀) := by
      dsimp only [Xt]; rw [sub_smul, one_smul, smul_sub]; abel
    have h1 := hmin Xt
    have hconv : g Xt ≤ (1 - t) * g X₀ + t * g W :=
      hg.2 (Set.mem_univ X₀) (Set.mem_univ W) (by linarith) ht.le (by linarith)
    have hquad : frobNormSq Xt =
        frobNormSq X₀ + 2 * t * frobInner X₀ (W - X₀) + t ^ 2 * frobNormSq (W - X₀) := by
      have : Xt = X₀ + t • (W - X₀) := by rw [← hXt_sub]; abel
      rw [this, frobNormSq_add, frobInner_smul_right, frobNormSq_smul]
      ring
    have hcomb : 0 ≤ t * (g W - g X₀ + frobInner X₀ (W - X₀) + (t / 2) * frobNormSq (W - X₀)) := by
      nlinarith
    exact nonneg_of_mul_nonneg_right hcomb ht
  by_contra hlt
  push Not at hlt
  set d := -(g W - g X₀ + frobInner X₀ (W - X₀))
  have hd : 0 < d := by linarith
  let t := min (1 : ℝ) (d / (frobNormSq (W - X₀) + 1))
  have htpos : 0 < t := lt_min (by norm_num) (div_pos hd (by linarith [frobNormSq_nonneg (W - X₀)]))
  have h1 := hineq t htpos (min_le_left _ _)
  have h2 : t * frobNormSq (W - X₀) ≤ d := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (d / (frobNormSq (W - X₀) + 1)))
      (by linarith [frobNormSq_nonneg (W - X₀)] : 0 ≤ frobNormSq (W - X₀) + 1)
    rw [div_mul_cancel₀ _ (by linarith [frobNormSq_nonneg (W - X₀)])] at this
    nlinarith [htpos]
  linarith

private lemma fTau_strict_min_unique {n₁ n₂ : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {C : Set (Matrix (Fin n₁) (Fin n₂) ℝ)} (hC : Convex ℝ C)
    {X₁ X₂ : Matrix (Fin n₁) (Fin n₂) ℝ} (h1 : X₁ ∈ C) (h2 : X₂ ∈ C)
    (hmin1 : ∀ W ∈ C, fTau τ X₁ ≤ fTau τ W) (hmin2 : ∀ W ∈ C, fTau τ X₂ ≤ fTau τ W) :
    X₁ = X₂ := by
  let M := (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂
  have hM : M ∈ C := hC h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have h12 : fTau τ X₁ = fTau τ X₂ := le_antisymm (hmin1 X₂ h2) (hmin2 X₁ h1)
  have hMnuc : nuclearNorm M ≤ (1 / 2) * nuclearNorm X₁ + (1 / 2) * nuclearNorm X₂ :=
    (convexOn_nuclearNorm n₁ n₂).2 (Set.mem_univ X₁) (Set.mem_univ X₂)
      (by norm_num) (by norm_num) (by norm_num)
  have hpar : frobNormSq M + (1 / 4) * frobNormSq (X₁ - X₂) =
      (1 / 2) * frobNormSq X₁ + (1 / 2) * frobNormSq X₂ := by
    dsimp only [M]
    rw [frobNormSq_add, frobNormSq_smul, frobNormSq_smul, frobInner_smul_left,
      frobInner_smul_right, frobNormSq_sub]
    ring
  have hle : fTau τ X₁ ≤ fTau τ M := hmin1 M hM
  unfold fTau at hle h12
  have h0 : frobNormSq (X₁ - X₂) ≤ 0 := by nlinarith
  exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp (le_antisymm h0 (frobNormSq_nonneg _)))

theorem prove_claim_6 : claim_6 := by
  intro n₁ n₂ m τ L F δ X y hτ hL hF_conv hF_lip hδ hpd hy0 hiter
  rcases hpd with ⟨X_star, y_star, hpd_star⟩
  rcases hδ with ⟨δ_min, δ_max, hδ_min, hδ_max, hδ_bnd⟩
  have hy_nn : ∀ k i, 0 ≤ y k i := by
    intro k
    induction k with
    | zero => exact hy0
    | succ k _ =>
      intro i
      rw [(hiter k).2]
      exact le_max_right _ _
  have hX_star_feas : ∀ i, F X_star i ≤ 0 := by
    intro i
    have hfix := prove_claim_5 τ F X_star y_star hpd_star 1 (by norm_num)
    have hi := congrFun hfix i
    dsimp only [posPartVec] at hi
    rw [one_mul] at hi
    have : y_star i + F X_star i ≤ y_star i := by
      calc y_star i + F X_star i ≤ max (y_star i + F X_star i) 0 := le_max_left _ _
        _ = y_star i := hi.symm
    linarith
  have hX_star_comp : vecInner y_star (F X_star) = 0 := by
    have h1 := hpd_star.2.2 0 (fun _ => le_refl 0)
    unfold lagrangian at h1
    have h0 : vecInner (0 : Fin m → ℝ) (F X_star) = 0 := by simp [vecInner]
    have hle : vecInner y_star (F X_star) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hpd_star.1 i) (hX_star_feas i)
    linarith
  have hX_star_opt : ∀ W, (∀ i, F W i ≤ 0) → fTau τ X_star ≤ fTau τ W := by
    intro W hW
    have h1 := hpd_star.2.1 W
    unfold lagrangian at h1
    have hle : vecInner y_star (F W) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hpd_star.1 i) (hW i)
    linarith
  have hC_conv : Convex ℝ {W : Matrix (Fin n₁) (Fin n₂) ℝ | ∀ i, F W i ≤ 0} := by
    intro W₁ h1 W₂ h2 a b ha hb hab i
    have hc := (hF_conv i).2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha hb hab
    simp only [smul_eq_mul] at hc
    have hW1 : F W₁ i ≤ 0 := h1 i
    have hW2 : F W₂ i ≤ 0 := h2 i
    nlinarith
  refine ⟨X_star, ⟨hX_star_feas, hX_star_opt⟩, fun W hW hWmin => ?_, ?_⟩
  · exact fTau_strict_min_unique hτ.le hC_conv hW hX_star_feas hWmin hX_star_opt
  · have hcrucial : ∀ k,
        vecInner (y k - y_star) (F (X k) - F X_star) ≤ -frobNormSq (X k - X_star) := by
      intro k
      let gk : Matrix (Fin n₁) (Fin n₂) ℝ → ℝ := fun W => τ * nuclearNorm W + vecInner (y k) (F W)
      let gs : Matrix (Fin n₁) (Fin n₂) ℝ → ℝ := fun W => τ * nuclearNorm W + vecInner y_star (F W)
      have hgk_conv : ConvexOn ℝ Set.univ gk := by
        refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab => ?_⟩
        dsimp only [gk]
        simp only [smul_eq_mul]
        have hn := (convexOn_nuclearNorm n₁ n₂).2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha hb hab
        simp only [smul_eq_mul] at hn
        have hsum : vecInner (y k) (F (a • W₁ + b • W₂)) ≤
            a * vecInner (y k) (F W₁) + b * vecInner (y k) (F W₂) := by
          unfold vecInner
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have hc := (hF_conv i).2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha hb hab
          simp only [smul_eq_mul] at hc
          nlinarith [hy_nn k i]
        nlinarith
      have hgs_conv : ConvexOn ℝ Set.univ gs := by
        refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab => ?_⟩
        dsimp only [gs]
        simp only [smul_eq_mul]
        have hn := (convexOn_nuclearNorm n₁ n₂).2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha hb hab
        simp only [smul_eq_mul] at hn
        have hsum : vecInner y_star (F (a • W₁ + b • W₂)) ≤
            a * vecInner y_star (F W₁) + b * vecInner y_star (F W₂) := by
          unfold vecInner
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have hc := (hF_conv i).2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha hb hab
          simp only [smul_eq_mul] at hc
          nlinarith [hpd_star.1 i]
        nlinarith
      have hmin_k : ∀ W, gk (X k) + (1 / 2) * frobNormSq (X k) ≤ gk W + (1 / 2) * frobNormSq W := by
        intro W
        have := (hiter k).1 W
        unfold lagrangian fTau at this
        dsimp only [gk]; linarith
      have hmin_s : ∀ W, gs X_star + (1 / 2) * frobNormSq X_star ≤ gs W + (1 / 2) * frobNormSq W := by
        intro W
        have := hpd_star.2.1 W
        unfold lagrangian fTau at this
        dsimp only [gs]; linarith
      have h1 := min_convex_add_half_frob_ineq gk hgk_conv hmin_k X_star
      have h2 := min_convex_add_half_frob_ineq gs hgs_conv hmin_s (X k)
      dsimp only [gk, gs] at h1 h2
      have hfrob_sum : frobInner (X k) (X_star - X k) + frobInner X_star (X k - X_star) =
          -frobNormSq (X k - X_star) := by
        have hneg : X_star - X k = -(X k - X_star) := by abel
        rw [hneg, ← neg_one_smul ℝ (X k - X_star), frobInner_smul_right]
        unfold frobNormSq
        rw [frobInner_sub_left]
        ring
      have hvec_sum :
          (vecInner (y k) (F X_star) - vecInner (y k) (F (X k))) +
          (vecInner y_star (F (X k)) - vecInner y_star (F X_star)) =
          -vecInner (y k - y_star) (F (X k) - F X_star) := by
        unfold vecInner
        simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
        ring
      linarith
    set β : ℝ := δ_min * (2 - δ_max * L ^ 2)
    have hβ : 0 < β := by
      have h1 : δ_max * L ^ 2 < 2 := (lt_div_iff₀ (pow_pos hL 2)).mp hδ_max
      exact mul_pos hδ_min (by linarith)
    refine fejer_tendsto_zero X X_star (fun k => vecNormSq (y k - y_star)) β hβ
      (fun k => vecNormSq_nonneg _) (fun k => ?_)
    have hδk_pos : 0 < δ k := lt_of_lt_of_le hδ_min (hδ_bnd k).1
    have hfix := prove_claim_5 τ F X_star y_star hpd_star (δ k) hδk_pos
    have hnonexp : vecNormSq (y (k + 1) - y_star) ≤
        vecNormSq ((y k - y_star) + δ k • (F (X k) - F X_star)) := by
      rw [(hiter k).2]
      conv_lhs => rhs; rw [hfix]
      have hsub : (fun i => y k i + δ k * F (X k) i) - (fun i => y_star i + δ k * F X_star i) =
          (y k - y_star) + δ k • (F (X k) - F X_star) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [← hsub]
      exact posPartVec_nonexpansive _ _
    have hexp : vecNormSq ((y k - y_star) + δ k • (F (X k) - F X_star)) =
        vecNormSq (y k - y_star) + 2 * δ k * vecInner (y k - y_star) (F (X k) - F X_star) +
          (δ k) ^ 2 * vecNormSq (F (X k) - F X_star) := by
      rw [vecNormSq_add, vecInner_comm (y k - y_star), vecInner_smul_left,
        vecInner_comm (F (X k) - F X_star), vecNormSq_smul]
      ring
    have hlip_sq : vecNormSq (F (X k) - F X_star) ≤ L ^ 2 * frobNormSq (X k - X_star) := by
      have h1 := hF_lip (X k) X_star
      have h2 : (vecNorm (fun i => F (X k) i - F X_star i)) ^ 2 ≤
          (L * frobNorm (X k - X_star)) ^ 2 := by
        nlinarith [vecNorm_nonneg (fun i => F (X k) i - F X_star i),
          mul_nonneg hL.le (frobNorm_nonneg (X k - X_star))]
      rw [vecNorm_sq, mul_pow, frobNorm_sq] at h2
      exact h2
    have hβ_le : β ≤ 2 * δ k - (δ k) ^ 2 * L ^ 2 := by
      have hlo := (hδ_bnd k).1
      have hhi := (hδ_bnd k).2
      have h2pos : 0 ≤ 2 - δ_max * L ^ 2 := by
        have : δ_max * L ^ 2 < 2 := (lt_div_iff₀ (pow_pos hL 2)).mp hδ_max
        linarith
      calc β = δ_min * (2 - δ_max * L ^ 2) := rfl
        _ ≤ δ k * (2 - δ_max * L ^ 2) := mul_le_mul_of_nonneg_right hlo h2pos
        _ ≤ δ k * (2 - δ k * L ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hδk_pos.le
            nlinarith [pow_nonneg hL.le 2]
        _ = 2 * δ k - (δ k) ^ 2 * L ^ 2 := by ring
    have hcr := hcrucial k
    nlinarith [frobNormSq_nonneg (X k - X_star), sq_nonneg (δ k)]

-- ============================================================================
-- Part 9: Linear Strong Duality, Corollary 4.5 (claim_7) & Theorem 4.2 (claim_4)
-- ============================================================================

private lemma matrix_eq_sum_single {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    X = ∑ i : Fin n₁, ∑ j : Fin n₂, X i j • Matrix.single i j (1 : ℝ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hjc; simp [hjc]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hir]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma vecNorm_add_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : vecNormSq (u + v) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNormSq_add]
    have hcs := vecInner_le_mul_vecNorm u v
    have hu := vecNorm_sq u; have hv := vecNorm_sq v
    nlinarith
  calc vecNorm (u + v) ≤ Real.sqrt ((vecNorm u + vecNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = vecNorm u + vecNorm v := Real.sqrt_sq (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))

private lemma vecNorm_sum_le {ι : Type*} {m : ℕ} (s : Finset ι) (g : ι → Fin m → ℝ) :
    vecNorm (∑ k ∈ s, g k) ≤ ∑ k ∈ s, vecNorm (g k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [vecNorm, vecNormSq, vecInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

private lemma linAdjoint_inner {n₁ n₂ m : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin m → ℝ))
    (y : Fin m → ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    frobInner (linAdjoint A y) X = vecInner y (A X) := by
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul]
  unfold frobInner linAdjoint vecInner
  simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma linOpNorm_bound {n₁ n₂ m : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin m → ℝ))
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    vecNorm (A X) ≤ linOpNorm A * frobNorm X := by
  by_cases hX0 : X = 0
  · subst hX0; simp [vecNorm, vecNormSq, vecInner, frobNorm, frobNormSq, frobInner]
  have hpos : 0 < frobNorm X :=
    lt_of_le_of_ne (frobNorm_nonneg X) (Ne.symm (mt (frobNorm_eq_zero_iff X).mp hX0))
  let U := (frobNorm X)⁻¹ • X
  have hU1 : frobNorm U = 1 := by
    rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hbdd : BddAbove {r : ℝ | ∃ W : Matrix (Fin n₁) (Fin n₂) ℝ,
      frobNorm W = 1 ∧ r = vecNorm (A W)} := by
    let B : ℝ := ∑ i : Fin n₁, ∑ j : Fin n₂, vecNorm (A (Matrix.single i j 1))
    refine ⟨B, ?_⟩
    rintro r ⟨W, hW1, rfl⟩
    have hAW : A W = ∑ i : Fin n₁, ∑ j : Fin n₂, W i j • A (Matrix.single i j 1) := by
      conv_lhs => rw [matrix_eq_sum_single W]
      simp only [map_sum, map_smul]
    rw [hAW]
    calc vecNorm (∑ i : Fin n₁, ∑ j : Fin n₂, W i j • A (Matrix.single i j 1))
        ≤ ∑ i : Fin n₁, vecNorm (∑ j : Fin n₂, W i j • A (Matrix.single i j 1)) := vecNorm_sum_le _ _
      _ ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, vecNorm (W i j • A (Matrix.single i j 1)) :=
          Finset.sum_le_sum fun i _ => vecNorm_sum_le _ _
      _ ≤ B := by
          dsimp only [B]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hsm : vecNorm (W i j • A (Matrix.single i j 1)) =
              |W i j| * vecNorm (A (Matrix.single i j 1)) := by
            unfold vecNorm
            rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
          rw [hsm]
          have hWij : |W i j| ≤ 1 := by
            have h1 : (W i j) ^ 2 ≤ frobNormSq W := entry_sq_le_frobNormSq W i j
            have hsq1 : frobNormSq W = 1 := by rw [← frobNorm_sq W, hW1, one_pow]
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt ((W i j) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
              _ = 1 := Real.sqrt_one
          nlinarith [vecNorm_nonneg (A (Matrix.single i j 1))]
  have hle : vecNorm (A U) ≤ linOpNorm A := le_csSup hbdd ⟨U, hU1, rfl⟩
  have hAU : vecNorm (A U) = (frobNorm X)⁻¹ * vecNorm (A X) := by
    dsimp only [U]
    rw [map_smul]
    unfold vecNorm
    rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hpos).le]
  rw [hAU] at hle
  have := mul_le_mul_of_nonneg_right hle hpos.le
  rwa [mul_comm _ (frobNorm X), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this

private lemma linear_strong_duality {n₁ n₂ m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ)
    (hfeas : ∃ X₀, A X₀ = b) :
    ∃ (X_star : Matrix (Fin n₁) (Fin n₂) ℝ) (y_star : Fin m → ℝ),
      A X_star = b ∧
      (∀ X, A X = b → fTau τ X_star ≤ fTau τ X) ∧
      Subgrad (fTau τ) X_star (linAdjoint A y_star) := by
  rcases hfeas with ⟨X₀, hX₀⟩
  have hfX0_nn : 0 ≤ fTau τ X₀ := by
    unfold fTau; linarith [mul_nonneg hτ (nuclearNorm_nonneg X₀), frobNormSq_nonneg X₀]
  let R : ℝ := Real.sqrt (2 * fTau τ X₀)
  let K : Set (Matrix (Fin n₁) (Fin n₂) ℝ) := {X | A X = b} ∩ frobBox R
  have hX₀_K : X₀ ∈ K := by
    refine ⟨hX₀, mem_frobBox_of_frobNormSq_le (Real.sqrt_nonneg _) ?_⟩
    rw [Real.sq_sqrt (by linarith)]
    unfold fTau; nlinarith [nuclearNorm_nonneg X₀]
  have hA_cont : Continuous A := A.continuous_of_finiteDimensional
  have hK_closed : IsClosed K :=
    (isClosed_eq hA_cont continuous_const).inter (isClosed_frobBox R)
  have hK_comp : IsCompact K :=
    (isCompact_frobBox R).of_isClosed_subset hK_closed Set.inter_subset_right
  obtain ⟨X_star, hXs_K, hXs_minK⟩ :=
    hK_comp.exists_isMinOn ⟨X₀, hX₀_K⟩ (continuous_fTau τ).continuousOn
  have hXs_opt : ∀ X, A X = b → fTau τ X_star ≤ fTau τ X := by
    intro X hAX
    by_cases hXK : X ∈ K
    · exact hXs_minK hXK
    · have hnotbox : X ∉ frobBox R := fun hb => hXK ⟨hAX, hb⟩
      have hsq : 2 * fTau τ X₀ < frobNormSq X := by
        have := frobNormSq_gt_of_not_mem_frobBox (Real.sqrt_nonneg _) hnotbox
        rwa [Real.sq_sqrt (by linarith)] at this
      have hX0_le_X : fTau τ X₀ ≤ fTau τ X := by
        have hX : (1 / 2) * frobNormSq X ≤ fTau τ X := by
          unfold fTau; linarith [mul_nonneg hτ (nuclearNorm_nonneg X)]
        linarith
      exact (hXs_minK hX₀_K).trans hX0_le_X
  let S : Set (Matrix (Fin n₁) (Fin n₂) ℝ × ℝ) := {p | fTau τ p.1 < p.2}
  let T : Set (Matrix (Fin n₁) (Fin n₂) ℝ × ℝ) := {p | A p.1 = b ∧ p.2 = fTau τ X_star}
  have hS_conv : Convex ℝ S := by
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
    change fTau τ p₁.1 < p₁.2 at hp₁
    change fTau τ p₂.1 < p₂.2 at hp₂
    change fTau τ (t₁ • p₁.1 + t₂ • p₂.1) < t₁ * p₁.2 + t₂ * p₂.2
    have hft_conv : ConvexOn ℝ Set.univ (fTau (n₁ := n₁) (n₂ := n₂) τ) := by
      refine ⟨convex_univ, fun W₁ _ W₂ _ x y hx hy hxy => ?_⟩
      simp only [smul_eq_mul]
      unfold fTau
      have hn := (convexOn_nuclearNorm n₁ n₂).2 (Set.mem_univ W₁) (Set.mem_univ W₂) hx hy hxy
      simp only [smul_eq_mul] at hn
      have hq : frobNormSq (x • W₁ + y • W₂) ≤ x * frobNormSq W₁ + y * frobNormSq W₂ := by
        rw [frobNormSq_add, frobNormSq_smul, frobNormSq_smul, frobInner_smul_left,
          frobInner_smul_right]
        have hsub_nn : 0 ≤ x * y * frobNormSq (W₁ - W₂) :=
          mul_nonneg (mul_nonneg hx hy) (frobNormSq_nonneg _)
        rw [frobNormSq_sub] at hsub_nn
        have hx1 : x = 1 - y := by linarith
        rw [hx1] at hsub_nn ⊢
        nlinarith
      nlinarith
    have h1 := hft_conv.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ht₁ ht₂ ht
    simp only [smul_eq_mul] at h1
    have h2 : t₁ * fTau τ p₁.1 + t₂ * fTau τ p₂.1 < t₁ * p₁.2 + t₂ * p₂.2 := by
      by_cases ht10 : t₁ = 0
      · subst ht10
        have ht21 : t₂ = 1 := by linarith
        subst ht21
        simp only [zero_mul, one_mul, zero_add]
        exact hp₂
      · have ht1p : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht10)
        nlinarith [mul_pos ht1p (sub_pos.mpr hp₁), mul_nonneg ht₂ (sub_nonneg.mpr hp₂.le)]
    exact lt_of_le_of_lt h1 h2
  have hS_open : IsOpen S := isOpen_lt ((continuous_fTau τ).comp continuous_fst) continuous_snd
  have hT_conv : Convex ℝ T := by
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
    refine ⟨?_, ?_⟩
    · change A (t₁ • p₁.1 + t₂ • p₂.1) = b
      rw [map_add, map_smul, map_smul, hp₁.1, hp₂.1, ← add_smul, ht, one_smul]
    · change t₁ * p₁.2 + t₂ * p₂.2 = fTau τ X_star
      rw [hp₁.2, hp₂.2]; linear_combination fTau τ X_star * ht
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro p hpS hpT
    have hopt := hXs_opt p.1 hpT.1
    change fTau τ p.1 < p.2 at hpS
    linarith [hpT.2]
  obtain ⟨L, u, hLS, hLT⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hdisj
  have hL_split : ∀ (W : Matrix (Fin n₁) (Fin n₂) ℝ) (t : ℝ),
      L (W, t) = L (W, 0) + t * L (0, 1) := by
    intro W t
    have : (W, t) = (W, (0 : ℝ)) + t • ((0 : Matrix (Fin n₁) (Fin n₂) ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have hα_neg : L (0, 1) < 0 := by
    have hle : L (0, 1) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let t := max (fTau τ X_star + 1) ((u - L (X_star, 0)) / L (0, 1) + 1)
      have htS : (X_star, t) ∈ S :=
        show fTau τ X_star < t from lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have h1 := hLS _ htS
      rw [hL_split] at h1
      have h2 : (u - L (X_star, 0)) / L (0, 1) + 1 ≤ t := le_max_right _ _
      have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
      rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h3
      linarith
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hS_star : (X_star, fTau τ X_star + 1) ∈ S := by change fTau τ X_star < fTau τ X_star + 1; linarith
      have hT_star : (X_star, fTau τ X_star) ∈ T := ⟨hXs_K.1, rfl⟩
      have h1 := hLS _ hS_star
      have h2 := hLT _ hT_star
      rw [hL_split, heq, mul_zero, add_zero] at h1 h2
      linarith
  set α : ℝ := -L (0, 1)
  have hα : 0 < α := by linarith
  let Z_star : Matrix (Fin n₁) (Fin n₂) ℝ :=
    Matrix.of fun i j => L (Matrix.single i j (1 : ℝ), 0) / α
  have hZ_rep : ∀ W : Matrix (Fin n₁) (Fin n₂) ℝ, frobInner Z_star W = L (W, 0) / α := by
    intro W
    have hW := matrix_eq_sum_single W
    have hpair : (W, (0 : ℝ)) =
        ∑ i : Fin n₁, ∑ j : Fin n₂, W i j • (Matrix.single i j (1 : ℝ), (0 : ℝ)) := by
      rw [Prod.ext_iff]
      refine ⟨?_, ?_⟩
      · simpa only [Prod.fst_sum, Prod.smul_fst] using hW
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
    conv_rhs => rw [hpair]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_div]
    unfold frobInner Z_star
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply]
    ring
  have hZ_sub : Subgrad (fTau τ) X_star Z_star := by
    intro W
    have hT_star : (X_star, fTau τ X_star) ∈ T := ⟨hXs_K.1, rfl⟩
    have h2 := hLT _ hT_star
    rw [hL_split] at h2
    have h1 : ∀ ε : ℝ, 0 < ε → L (W, 0) - α * (fTau τ W + ε) < u := by
      intro ε hε
      have hmem : (W, fTau τ W + ε) ∈ S := by change fTau τ W < fTau τ W + ε; linarith
      have := hLS _ hmem
      rw [hL_split] at this
      dsimp only [α]; linarith
    have hlim : L (W, 0) - α * fTau τ W ≤ u := by
      by_contra hgt
      push Not at hgt
      have hε : 0 < (L (W, 0) - α * fTau τ W - u) / (2 * α) := div_pos (by linarith) (by linarith)
      have hbad := h1 _ hε
      have hmul : α * ((L (W, 0) - α * fTau τ W - u) / (2 * α)) =
          (L (W, 0) - α * fTau τ W - u) / 2 := by field_simp [hα.ne']
      linarith
    have h3 : L (W, 0) - α * fTau τ W ≤ L (X_star, 0) - α * fTau τ X_star := by
      dsimp only [α] at hlim ⊢; linarith
    have h4 : (L (W, 0) - L (X_star, 0)) / α ≤ fTau τ W - fTau τ X_star := by
      rw [div_le_iff₀ hα]; linarith
    rw [sub_div] at h4
    rw [frobInner_sub_right, hZ_rep W, hZ_rep X_star]
    linarith
  have hZ_ker : ∀ H : Matrix (Fin n₁) (Fin n₂) ℝ, A H = 0 → frobInner Z_star H = 0 := by
    intro H hAH
    have hge : ∀ c : ℝ, u ≤ L (X_star, 0) + c * L (H, 0) - α * fTau τ X_star := by
      intro c
      have hmem : (X_star + c • H, fTau τ X_star) ∈ T := by
        refine ⟨?_, rfl⟩
        rw [map_add, map_smul, hXs_K.1, hAH, smul_zero, add_zero]
      have h := hLT _ hmem
      have hsplit : (X_star + c • H, fTau τ X_star) =
          (X_star, (0 : ℝ)) + c • (H, (0 : ℝ)) + fTau τ X_star • ((0 : Matrix (Fin n₁) (Fin n₂) ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hsplit, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
      dsimp only [α]; linarith
    have hLH0 : L (H, 0) = 0 := by
      by_contra hne
      let c := (u - L (X_star, 0) + α * fTau τ X_star - 1) / L (H, 0)
      have hc := hge c
      have : c * L (H, 0) = u - L (X_star, 0) + α * fTau τ X_star - 1 :=
        div_mul_cancel₀ _ hne
      linarith
    rw [hZ_rep H, hLH0, zero_div]
  let φ : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun H => frobInner Z_star H
      map_add' := fun H₁ H₂ => frobInner_add_right Z_star H₁ H₂
      map_smul' := fun c H => by simpa [smul_eq_mul] using frobInner_smul_right c Z_star H }
  have hker_le : LinearMap.ker A ≤ LinearMap.ker φ := fun H hH => hZ_ker H hH
  let q : (LinearMap.range A) →ₗ[ℝ] ℝ :=
    (Submodule.liftQ (LinearMap.ker A) φ hker_le).comp (LinearMap.quotKerEquivRange A).symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend q
  let y_star : Fin m → ℝ := fun i => ψ (Pi.single i (1 : ℝ))
  have hy_eq : linAdjoint A y_star = Z_star := by
    have hinner : ∀ H, frobInner (linAdjoint A y_star) H = frobInner Z_star H := by
      intro H
      rw [linAdjoint_inner]
      have hψ_rep : ∀ v : Fin m → ℝ, vecInner y_star v = ψ v := by
        intro v
        have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Ne.symm hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        conv_rhs => rw [hv]
        simp only [map_sum, map_smul, smul_eq_mul]
        unfold vecInner y_star
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hψ_rep (A H)]
      have hmem : A H ∈ LinearMap.range A := LinearMap.mem_range_self A H
      have h1 : ψ (A H) = q ⟨A H, hmem⟩ := by
        have := LinearMap.congr_fun hψ ⟨A H, hmem⟩
        simpa using this
      rw [h1]
      change Submodule.liftQ (LinearMap.ker A) φ hker_le
        ((LinearMap.quotKerEquivRange A).symm ⟨A H, hmem⟩) = φ H
      have hquot : (LinearMap.quotKerEquivRange A).symm ⟨A H, hmem⟩ =
          Submodule.Quotient.mk H := by
        apply (LinearMap.quotKerEquivRange A).injective
        simp
      rw [hquot]
      rfl
    ext i j
    have h := hinner (Matrix.single i j (1 : ℝ))
    have h1 : ∀ M : Matrix (Fin n₁) (Fin n₂) ℝ, frobInner M (Matrix.single i j (1 : ℝ)) = M i j := by
      intro M
      unfold frobInner
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro c _ hcj; simp [Ne.symm hcj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro r _ hri
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [Ne.symm hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [h1, h1] at h
  exact ⟨X_star, y_star, hXs_K.1, hXs_opt, hy_eq.symm ▸ hZ_sub⟩

theorem prove_claim_7 : claim_7 := by
  intro n₁ n₂ m τ A b δ hτ hfeas hAnorm hδ
  rcases hδ with ⟨δ_min, δ_max, hδ_min, hδ_max, hδ_bnd⟩
  obtain ⟨X_star, y_star, hAXs, hXs_opt, hXs_sub⟩ := linear_strong_duality hτ.le A b hfeas
  have hC_conv : Convex ℝ {X : Matrix (Fin n₁) (Fin n₂) ℝ | A X = b} := by
    intro X₁ h1 X₂ h2 x y _ _ hxy
    change A (x • X₁ + y • X₂) = b
    rw [map_add, map_smul, map_smul, h1, h2, ← add_smul, hxy, one_smul]
  refine ⟨X_star, ⟨hAXs, hXs_opt⟩, fun X hAX hXmin => ?_, ?_⟩
  · exact fTau_strict_min_unique hτ.le hC_conv hAX hAXs hXmin hXs_opt
  · set L : ℝ := linOpNorm A
    set β : ℝ := δ_min * (2 - δ_max * L ^ 2)
    have hβ : 0 < β := by
      have h1 : δ_max * L ^ 2 < 2 := (lt_div_iff₀ (pow_pos hAnorm 2)).mp hδ_max
      exact mul_pos hδ_min (by linarith)
    refine fejer_tendsto_zero (svtLin_X τ A b δ) X_star
      (fun k => vecNormSq (svtLin_y τ A b δ k - y_star)) β hβ
      (fun k => vecNormSq_nonneg _) (fun k => ?_)
    have hδk_pos : 0 < δ k := lt_of_lt_of_le hδ_min (hδ_bnd k).1
    have hXk_sub : Subgrad (fTau τ) (svtLin_X τ A b δ k) (linAdjoint A (svtLin_y τ A b δ k)) :=
      svtOp_subgrad_fTau hτ.le _
    have hmono := prove_claim_3 τ hτ.le (svtLin_X τ A b δ k) X_star
      (linAdjoint A (svtLin_y τ A b δ k)) (linAdjoint A y_star) hXk_sub hXs_sub
    have hcr : frobNormSq (svtLin_X τ A b δ k - X_star) ≤
        vecInner (svtLin_y τ A b δ k - y_star) (A (svtLin_X τ A b δ k - X_star)) := by
      have hlin : linAdjoint A (svtLin_y τ A b δ k) - linAdjoint A y_star =
          linAdjoint A (svtLin_y τ A b δ k - y_star) := by
        ext i j
        simp [linAdjoint, vecInner_sub_left]
      rwa [hlin, linAdjoint_inner] at hmono
    have hupd : svtLin_y τ A b δ (k + 1) - y_star =
        (svtLin_y τ A b δ k - y_star) - δ k • A (svtLin_X τ A b δ k - X_star) := by
      ext i
      simp only [svtLin_y, svtLin_X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, hAXs]
      ring
    rw [hupd]
    have hexp : vecNormSq ((svtLin_y τ A b δ k - y_star) - δ k • A (svtLin_X τ A b δ k - X_star)) =
        vecNormSq (svtLin_y τ A b δ k - y_star) -
          2 * δ k * vecInner (svtLin_y τ A b δ k - y_star) (A (svtLin_X τ A b δ k - X_star)) +
          (δ k) ^ 2 * vecNormSq (A (svtLin_X τ A b δ k - X_star)) := by
      have hneg : (svtLin_y τ A b δ k - y_star) - δ k • A (svtLin_X τ A b δ k - X_star) =
          (svtLin_y τ A b δ k - y_star) + (-δ k) • A (svtLin_X τ A b δ k - X_star) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hneg, vecNormSq_add, vecInner_comm (svtLin_y τ A b δ k - y_star),
        vecInner_smul_left, vecInner_comm (A (svtLin_X τ A b δ k - X_star)), vecNormSq_smul]
      ring
    rw [hexp]
    have hop_sq : vecNormSq (A (svtLin_X τ A b δ k - X_star)) ≤
        L ^ 2 * frobNormSq (svtLin_X τ A b δ k - X_star) := by
      have h1 := linOpNorm_bound A (svtLin_X τ A b δ k - X_star)
      have h2 : (vecNorm (A (svtLin_X τ A b δ k - X_star))) ^ 2 ≤
          (L * frobNorm (svtLin_X τ A b δ k - X_star)) ^ 2 := by
        nlinarith [vecNorm_nonneg (A (svtLin_X τ A b δ k - X_star)),
          mul_nonneg hAnorm.le (frobNorm_nonneg (svtLin_X τ A b δ k - X_star))]
      rw [vecNorm_sq, mul_pow, frobNorm_sq] at h2
      exact h2
    have hβ_le : β ≤ 2 * δ k - (δ k) ^ 2 * L ^ 2 := by
      have hlo := (hδ_bnd k).1
      have hhi := (hδ_bnd k).2
      have h2pos : 0 ≤ 2 - δ_max * L ^ 2 := by
        have : δ_max * L ^ 2 < 2 := (lt_div_iff₀ (pow_pos hAnorm 2)).mp hδ_max
        linarith
      calc β = δ_min * (2 - δ_max * L ^ 2) := rfl
        _ ≤ δ k * (2 - δ_max * L ^ 2) := mul_le_mul_of_nonneg_right hlo h2pos
        _ ≤ δ k * (2 - δ k * L ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hδk_pos.le
            nlinarith [pow_nonneg hAnorm.le 2]
        _ = 2 * δ k - (δ k) ^ 2 * L ^ 2 := by ring
    nlinarith [frobNormSq_nonneg (svtLin_X τ A b δ k - X_star), sq_nonneg (δ k)]

theorem prove_claim_4 : claim_4 := by
  intro n₁ n₂ τ Ω M δ hτ hδ
  rcases hδ with ⟨δ_min, δ_max, hδ_min, hδ_max, hδ_bnd⟩
  let e : Fin Ω.card ≃ Ω := Ω.equivFin.symm
  let A : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] (Fin Ω.card → ℝ) :=
    { toFun := fun X k => X (e k).1.1 (e k).1.2
      map_add' := fun _ _ => by ext k; rfl
      map_smul' := fun _ _ => by ext k; rfl }
  let b : Fin Ω.card → ℝ := A M
  have hA_eq_proj : ∀ X, A X = b ↔ projOmega Ω X = projOmega Ω M := by
    intro X
    constructor
    · intro h
      ext i j
      simp only [projOmega, Matrix.of_apply]
      split_ifs with hij
      · have hk := congrFun h (e.symm ⟨(i, j), hij⟩)
        simpa [A, b] using hk
      · rfl
    · intro h
      ext k
      have hk := congrFun (congrFun h (e k).1.1) (e k).1.2
      simpa [A, b, projOmega, (e k).2] using hk
  have hAdj_A : ∀ X, linAdjoint A (A X) = projOmega Ω X := by
    intro X
    ext i j
    simp only [linAdjoint, projOmega, Matrix.of_apply]
    unfold vecInner
    split_ifs with hij
    · rw [Finset.sum_eq_single (e.symm ⟨(i, j), hij⟩)]
      · change A X (e.symm ⟨(i, j), hij⟩) *
            (Matrix.single i j (1 : ℝ)) (e (e.symm ⟨(i, j), hij⟩)).1.1
              (e (e.symm ⟨(i, j), hij⟩)).1.2 = X i j
        simp [A]
      · intro k _ hkne
        have hne : (e k).1 ≠ (i, j) := fun heq => hkne (by
          have : e k = ⟨(i, j), hij⟩ := Subtype.ext heq
          simpa using congrArg e.symm this)
        have h0 : A (Matrix.single i j (1 : ℝ)) k = 0 := by
          change (Matrix.single i j (1 : ℝ)) (e k).1.1 (e k).1.2 = 0
          rw [Matrix.single_apply]
          split_ifs with h1
          · exact absurd (Prod.ext h1.1.symm h1.2.symm) hne
          · rfl
        rw [h0, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (e k).1 ≠ (i, j) := fun heq => hij (heq ▸ (e k).2)
      have h0 : A (Matrix.single i j (1 : ℝ)) k = 0 := by
        change (Matrix.single i j (1 : ℝ)) (e k).1.1 (e k).1.2 = 0
        rw [Matrix.single_apply]
        split_ifs with h1
        · exact absurd (Prod.ext h1.1.symm h1.2.symm) hne
        · rfl
      rw [h0, mul_zero]
  have hY_eq : ∀ k, svtMC_Y τ Ω M δ k = linAdjoint A (svtLin_y τ A b δ k) := by
    intro k
    induction k with
    | zero =>
      ext i j; simp [svtMC_Y, svtLin_y, linAdjoint, vecInner]
    | succ k ih =>
      simp only [svtMC_Y, svtLin_y, ih]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, linAdjoint, Matrix.of_apply]
      have h1 : vecInner (fun r => svtLin_y τ A b δ k r +
            δ k * (b r - A (svtOp τ (linAdjoint A (svtLin_y τ A b δ k))) r))
          (A (Matrix.single i j (1 : ℝ))) =
          vecInner (svtLin_y τ A b δ k) (A (Matrix.single i j (1 : ℝ))) +
          δ k * vecInner (A (M - svtOp τ (linAdjoint A (svtLin_y τ A b δ k))))
            (A (Matrix.single i j (1 : ℝ))) := by
        unfold vecInner
        simp only [b, map_sub, Pi.sub_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      change vecInner (svtLin_y τ A b δ k) (A (Matrix.single i j (1 : ℝ))) +
          δ k * projOmega Ω (M - svtOp τ (linAdjoint A (svtLin_y τ A b δ k))) i j =
        vecInner (fun r => svtLin_y τ A b δ k r +
            δ k * (b r - A (svtOp τ (linAdjoint A (svtLin_y τ A b δ k))) r))
          (A (Matrix.single i j (1 : ℝ)))
      rw [h1]
      have h2 : vecInner (A (M - svtOp τ (linAdjoint A (svtLin_y τ A b δ k))))
          (A (Matrix.single i j (1 : ℝ))) =
          projOmega Ω (M - svtOp τ (linAdjoint A (svtLin_y τ A b δ k))) i j :=
        congrFun (congrFun (hAdj_A (M - svtOp τ (linAdjoint A (svtLin_y τ A b δ k)))) i) j
      rw [h2]
  have hX_eq : ∀ k, svtMC_X τ Ω M δ k = svtLin_X τ A b δ k := fun k => by
    simp only [svtMC_X, svtLin_X, hY_eq k]
  obtain ⟨X_star, y_star, hAXs, hXs_opt, hXs_sub⟩ := linear_strong_duality hτ.le A b ⟨M, rfl⟩
  have hC_conv : Convex ℝ {X : Matrix (Fin n₁) (Fin n₂) ℝ | projOmega Ω X = projOmega Ω M} := by
    intro X₁ h1 X₂ h2 x y _ _ hxy
    change projOmega Ω X₁ = projOmega Ω M at h1
    change projOmega Ω X₂ = projOmega Ω M at h2
    change projOmega Ω (x • X₁ + y • X₂) = projOmega Ω M
    rw [← hA_eq_proj] at h1 h2 ⊢
    rw [map_add, map_smul, map_smul, h1, h2, ← add_smul, hxy, one_smul]
  have hXs_feas : projOmega Ω X_star = projOmega Ω M := (hA_eq_proj X_star).mp hAXs
  have hXs_opt' : ∀ X, projOmega Ω X = projOmega Ω M → fTau τ X_star ≤ fTau τ X :=
    fun X h => hXs_opt X ((hA_eq_proj X).mpr h)
  refine ⟨X_star, ⟨hXs_feas, hXs_opt'⟩, fun X hX hXmin => ?_, ?_⟩
  · exact fTau_strict_min_unique hτ.le hC_conv hX hXs_feas hXmin hXs_opt'
  · simp_rw [hX_eq]
    set β : ℝ := δ_min * (2 - δ_max)
    have hβ : 0 < β := mul_pos hδ_min (by linarith)
    refine fejer_tendsto_zero (svtLin_X τ A b δ) X_star
      (fun k => vecNormSq (svtLin_y τ A b δ k - y_star)) β hβ
      (fun k => vecNormSq_nonneg _) (fun k => ?_)
    have hδk_pos : 0 < δ k := lt_of_lt_of_le hδ_min (hδ_bnd k).1
    have hXk_sub : Subgrad (fTau τ) (svtLin_X τ A b δ k) (linAdjoint A (svtLin_y τ A b δ k)) :=
      svtOp_subgrad_fTau hτ.le _
    have hmono := prove_claim_3 τ hτ.le (svtLin_X τ A b δ k) X_star
      (linAdjoint A (svtLin_y τ A b δ k)) (linAdjoint A y_star) hXk_sub hXs_sub
    have hcr : frobNormSq (svtLin_X τ A b δ k - X_star) ≤
        vecInner (svtLin_y τ A b δ k - y_star) (A (svtLin_X τ A b δ k - X_star)) := by
      have hlin : linAdjoint A (svtLin_y τ A b δ k) - linAdjoint A y_star =
          linAdjoint A (svtLin_y τ A b δ k - y_star) := by
        ext i j; simp [linAdjoint, vecInner_sub_left]
      rwa [hlin, linAdjoint_inner] at hmono
    have hupd : svtLin_y τ A b δ (k + 1) - y_star =
        (svtLin_y τ A b δ k - y_star) - δ k • A (svtLin_X τ A b δ k - X_star) := by
      ext i
      simp only [svtLin_y, svtLin_X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, hAXs]
      ring
    rw [hupd]
    have hexp : vecNormSq ((svtLin_y τ A b δ k - y_star) - δ k • A (svtLin_X τ A b δ k - X_star)) =
        vecNormSq (svtLin_y τ A b δ k - y_star) -
          2 * δ k * vecInner (svtLin_y τ A b δ k - y_star) (A (svtLin_X τ A b δ k - X_star)) +
          (δ k) ^ 2 * vecNormSq (A (svtLin_X τ A b δ k - X_star)) := by
      have hneg : (svtLin_y τ A b δ k - y_star) - δ k • A (svtLin_X τ A b δ k - X_star) =
          (svtLin_y τ A b δ k - y_star) + (-δ k) • A (svtLin_X τ A b δ k - X_star) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hneg, vecNormSq_add, vecInner_comm (svtLin_y τ A b δ k - y_star),
        vecInner_smul_left, vecInner_comm (A (svtLin_X τ A b δ k - X_star)), vecNormSq_smul]
      ring
    rw [hexp]
    have hproj_le : vecNormSq (A (svtLin_X τ A b δ k - X_star)) ≤
        frobNormSq (svtLin_X τ A b δ k - X_star) := by
      have hA_proj : A (projOmega Ω (svtLin_X τ A b δ k - X_star)) =
          A (svtLin_X τ A b δ k - X_star) := by
        ext r; simp [A, projOmega, (e r).2]
      have h1 : vecNormSq (A (svtLin_X τ A b δ k - X_star)) =
          frobNormSq (projOmega Ω (svtLin_X τ A b δ k - X_star)) := by
        rw [frobNormSq]
        conv_rhs => arg 1; rw [← hAdj_A]
        rw [linAdjoint_inner, hA_proj, vecNormSq]
      rw [h1]
      unfold frobNormSq frobInner projOmega
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simp only [Matrix.of_apply]
      split_ifs
      · exact le_refl _
      · simp [mul_self_nonneg]
    have hβ_le : β ≤ 2 * δ k - (δ k) ^ 2 := by
      have hlo := (hδ_bnd k).1
      have hhi := (hδ_bnd k).2
      nlinarith
    nlinarith [frobNormSq_nonneg (svtLin_X τ A b δ k - X_star), sq_nonneg (δ k)]

end Audit.A6675
