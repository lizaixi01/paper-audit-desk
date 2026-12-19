import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7469

open scoped Matrix BigOperators

-- ============================================================================
-- Part 1: Core Definitions (Frobenius, Nuclear Norm, Subdifferential, Lagrangian)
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

noncomputable def nuclearNorm {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  ∑ i : Fin n₂, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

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

-- ============================================================================
-- Part 2: Formalized Claims (Lemma 4.1 and Lemma 4.3 of arXiv:0810.3286v1)
-- ============================================================================

/-- Lemma 4.1: Strong monotonicity of subgradients of f_τ for fixed τ > 0. -/
def claim_1 : Prop :=
  ∀ {n₁ n₂ : ℕ} (τ : ℝ), 0 < τ →
    ∀ (X X' Z Z' : Matrix (Fin n₁) (Fin n₂) ℝ),
      Subgrad (fTau τ) X Z → Subgrad (fTau τ) X' Z' →
      frobNormSq (X - X') ≤ frobInner (Z - Z') (X - X')

/-- Lemma 4.3: Primal-dual projection fixed-point identity under Section 4.2 assumptions. -/
def claim_2 : Prop :=
  ∀ {n₁ n₂ m : ℕ} (τ L : ℝ) (F : Matrix (Fin n₁) (Fin n₂) ℝ → Fin m → ℝ)
    (X_star : Matrix (Fin n₁) (Fin n₂) ℝ) (y_star : Fin m → ℝ),
    0 < τ →
    0 ≤ L →
    (∀ i, ConvexOn ℝ Set.univ (fun M => F M i)) →
    (∀ M₁ M₂, vecNorm (fun i => F M₁ i - F M₂ i) ≤ L * frobNorm (M₁ - M₂)) →
    IsPrimalDualOptimal τ F X_star y_star →
    ∀ δ : ℝ, 0 < δ →
      y_star = posPartVec (fun i => y_star i + δ * F X_star i)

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

theorem prove_claim_1 : claim_1 := by
  intro n₁ n₂ τ hτ X X' Z Z' hZ hZ'
  have h1 := subgrad_fTau_split hτ.le hZ X'
  have h2 := subgrad_fTau_split hτ.le hZ' X
  have hsum : frobInner (Z - X) (X' - X) + frobInner (Z' - X') (X - X') =
      frobNormSq (X - X') - frobInner (Z - Z') (X - X') := by
    have hneg : X' - X = -(X - X') := by abel
    rw [hneg, ← neg_one_smul ℝ (X - X'), frobInner_smul_right]
    unfold frobNormSq
    rw [frobInner_sub_left Z X, frobInner_sub_left Z' X', frobInner_sub_left Z Z',
      frobInner_sub_left X X']
    ring
  linarith

theorem prove_claim_2 : claim_2 := by
  intro n₁ n₂ m τ L F X_star y_star _ _ _ _ hpd δ hδ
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

end Audit.A7469
