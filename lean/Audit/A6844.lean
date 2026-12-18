import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6844

-- ============================================================================
-- Part 1: Canonical Definitions & Claim Statements for arXiv:1109.3799v1
-- (Li, Ren, Liu, Fu: Consensus of Multi-Agent Systems with General Linear and
--  Lipschitz Nonlinear Dynamics Using Distributed Adaptive Protocols)
-- ============================================================================

def adjMat {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

def lapMat {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = j then ∑ k : Fin N, adjMat G i k else -(adjMat G i j)

noncomputable def euclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin n, (v k) ^ 2)

def IsSmallestNonzeroEig {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) : Prop :=
  lam ≠ 0 ∧
  (∃ v : Fin N → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v) ∧
  ∀ μ : ℝ, μ ≠ 0 → (∃ v : Fin N → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v) → lam ≤ μ

-- Lemma 1 (Section II): Static consensus protocol for linear multi-agent systems
def claim_1 : Prop :=
  ∀ (N n p : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    G.Connected →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
      (P : Matrix (Fin n) (Fin n) ℝ),
      P.PosDef →
      (-(A * P + P * A.transpose - (2 : ℝ) • (B * B.transpose))).PosDef →
      ∀ (lam₂ c : ℝ),
        IsSmallestNonzeroEig (lapMat G) lam₂ →
        1 / lam₂ ≤ c →
        ∀ (x : Fin N → ℝ → Fin n → ℝ),
          (∀ (i : Fin N) (t : ℝ), 0 ≤ t →
            HasDerivAt (x i)
              (A.mulVec (x i t) +
                B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec
                  (∑ j : Fin N, adjMat G i j • (x i t - x j t)))) t) →
          ∀ i j : Fin N,
            Filter.Tendsto (fun t => euclidNorm (x i t - x j t)) Filter.atTop (nhds 0)

-- Theorem 1 (Section II): Adaptive consensus protocol for linear multi-agent systems
def claim_2 : Prop :=
  ∀ (N n p : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    G.Connected →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
      (P : Matrix (Fin n) (Fin n) ℝ),
      P.PosDef →
      (-(A * P + P * A.transpose - (2 : ℝ) • (B * B.transpose))).PosDef →
      ∀ (κ : Fin N → Fin N → ℝ),
        (∀ i j, 0 < κ i j) →
        (∀ i j, κ i j = κ j i) →
        ∀ (x : Fin N → ℝ → Fin n → ℝ) (c : Fin N → Fin N → ℝ → ℝ),
          (∀ i j, c i j 0 = c j i 0) →
          (∀ (i : Fin N) (t : ℝ), 0 ≤ t →
            HasDerivAt (x i)
              (A.mulVec (x i t) +
                B.mulVec ((-(B.transpose * P⁻¹)).mulVec
                  (∑ j : Fin N, (c i j t * adjMat G i j) • (x i t - x j t)))) t) →
          (∀ (i j : Fin N) (t : ℝ), 0 ≤ t →
            HasDerivAt (c i j)
              (κ i j * adjMat G i j *
                dotProduct (x i t - x j t)
                  ((P⁻¹ * B * B.transpose * P⁻¹).mulVec (x i t - x j t))) t) →
          (∀ i j : Fin N,
            Filter.Tendsto (fun t => euclidNorm (x i t - x j t)) Filter.atTop (nhds 0)) ∧
          (∀ i j : Fin N, ∃ L : ℝ, Filter.Tendsto (c i j) Filter.atTop (nhds L))

-- Theorem 2 (Section III): Adaptive consensus for Lipschitz nonlinear agents (printed statement)
def claim_3 : Prop :=
  ∀ (N n p : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    G.Connected →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
      (D₁ : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (γ : ℝ),
      0 < γ →
      (∀ u v : Fin n → ℝ, euclidNorm (f u - f v) ≤ γ * euclidNorm (u - v)) →
      ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (tDiag : Fin n → ℝ),
        Q.PosDef →
        0 < τ →
        (∀ k : Fin n, 0 < tDiag k) →
        (-(Matrix.fromBlocks
            (A * Q + Q * A.transpose - τ • (B * B.transpose) + (γ ^ 2) • (D₁ * Matrix.diagonal tDiag * D₁.transpose))
            Q Q (-(Matrix.diagonal tDiag)))).PosDef →
        ∀ (κ : Fin N → Fin N → ℝ),
          (∀ i j, 0 < κ i j) →
          (∀ i j, κ i j = κ j i) →
          ∀ (x : Fin N → ℝ → Fin n → ℝ) (c : Fin N → Fin N → ℝ → ℝ),
            (∀ i j, c i j 0 = c j i 0) →
            (∀ (i : Fin N) (t : ℝ), 0 ≤ t →
              HasDerivAt (x i)
                (A.mulVec (x i t) + D₁.mulVec (f (x i t)) +
                  B.mulVec ((-(B.transpose * Q⁻¹)).mulVec
                    (∑ j : Fin N, (c i j t * adjMat G i j) • (x i t - x j t)))) t) →
            (∀ (i j : Fin N) (t : ℝ), 0 ≤ t →
              HasDerivAt (c i j)
                (κ i j * adjMat G i j *
                  dotProduct (x i t - x j t)
                    ((Q⁻¹ * B * B.transpose * Q⁻¹).mulVec (x i t - x j t))) t) →
            (∀ i j : Fin N,
              Filter.Tendsto (fun t => euclidNorm (x i t - x j t)) Filter.atTop (nhds 0)) ∧
            (∀ i j : Fin N, ∃ L : ℝ, Filter.Tendsto (c i j) Filter.atTop (nhds L))

-- Theorem 3 (Section IV): Leader-follower adaptive consensus protocol
def claim_4 : Prop :=
  ∀ (N n p : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    G.Connected →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
      (P : Matrix (Fin n) (Fin n) ℝ),
      P.PosDef →
      (-(A * P + P * A.transpose - (2 : ℝ) • (B * B.transpose))).PosDef →
      ∀ (d : Fin N → ℝ),
        (∀ i, 0 ≤ d i) →
        (∃ i, 0 < d i) →
        ∀ (κ : Fin N → Fin N → ℝ) (κ_l : Fin N → ℝ),
          (∀ i j, 0 < κ i j) →
          (∀ i j, κ i j = κ j i) →
          (∀ i, 0 < κ_l i) →
          ∀ (x₀ : ℝ → Fin n → ℝ) (x : Fin N → ℝ → Fin n → ℝ)
            (c : Fin N → Fin N → ℝ → ℝ) (c_l : Fin N → ℝ → ℝ),
            (∀ i j, c i j 0 = c j i 0) →
            (∀ t : ℝ, 0 ≤ t → HasDerivAt x₀ (A.mulVec (x₀ t)) t) →
            (∀ (i : Fin N) (t : ℝ), 0 ≤ t →
              HasDerivAt (x i)
                (A.mulVec (x i t) +
                  B.mulVec ((-(B.transpose * P⁻¹)).mulVec
                    ((∑ j : Fin N, (c i j t * adjMat G i j) • (x i t - x j t)) +
                      (c_l i t * d i) • (x i t - x₀ t)))) t) →
            (∀ (i j : Fin N) (t : ℝ), 0 ≤ t →
              HasDerivAt (c i j)
                (κ i j * adjMat G i j *
                  dotProduct (x i t - x j t)
                    ((P⁻¹ * B * B.transpose * P⁻¹).mulVec (x i t - x j t))) t) →
            (∀ (i : Fin N) (t : ℝ), 0 ≤ t →
              HasDerivAt (c_l i)
                (κ_l i * d i *
                  dotProduct (x i t - x₀ t)
                    ((P⁻¹ * B * B.transpose * P⁻¹).mulVec (x i t - x₀ t))) t) →
            (∀ i : Fin N,
              Filter.Tendsto (fun t => euclidNorm (x i t - x₀ t)) Filter.atTop (nhds 0)) ∧
            (∀ i j : Fin N, ∃ L : ℝ, Filter.Tendsto (c i j) Filter.atTop (nhds L)) ∧
            (∀ i : Fin N, ∃ L : ℝ, Filter.Tendsto (c_l i) Filter.atTop (nhds L))

-- ============================================================================
-- Part 2: Shared Matrix, PosDef, Spectral Decomposition & Laplacian Engine
-- ============================================================================

private lemma posDef_iff_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    M.PosDef ↔ M.IsHermitian ∧ ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (M.mulVec v) := by
  constructor
  · intro hM
    refine ⟨hM.1, fun v hv => ?_⟩
    have hfv : (Finsupp.equivFunOnFinite.symm v) ≠ 0 := by
      intro h0
      apply hv
      ext i
      have := congrArg (fun f => f i) h0
      simpa using this
    have hpos := hM.2 hfv
    have heq : ((Finsupp.equivFunOnFinite.symm v).sum fun i xi =>
        (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * M i j * xj) =
        dotProduct v (M.mulVec v) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_assoc]
    rwa [← heq]
  · rintro ⟨hH, hpos⟩
    refine ⟨hH, fun x hx => ?_⟩
    have hv : (x : ι → ℝ) ≠ 0 := by
      intro h0; apply hx; ext i; exact congrFun h0 i
    have hlt := hpos (x : ι → ℝ) hv
    have heq : (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
        dotProduct (x : ι → ℝ) (M.mulVec (x : ι → ℝ)) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_assoc]
    rwa [heq]

private lemma isHermitian_real_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : M.IsHermitian ↔ M.transpose = M := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma dotProduct_mulVec_transpose {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct v (M.transpose.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma dotProduct_mulVec_comm_symm {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (hM : M.transpose = M) (u v : ι → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct v (M.mulVec u) := by
  rw [dotProduct_mulVec_transpose, hM]

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma dotProduct_self_eq_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    dotProduct v v = ∑ i : ι, (v i) ^ 2 := by
  simp [dotProduct, sq]

private lemma dotProduct_mulVec_BBt_nonneg {n p : ℕ}
    (B : Matrix (Fin n) (Fin p) ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((B * B.transpose).mulVec v) := by
  have h : dotProduct v ((B * B.transpose).mulVec v) = dotProduct (B.transpose.mulVec v) (B.transpose.mulVec v) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact dotProduct_self_nonneg _

private lemma dotProduct_mulVec_Gamma_nonneg {n p : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) (B : Matrix (Fin n) (Fin p) ℝ)
    (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((P⁻¹ * B * B.transpose * P⁻¹).mulVec v) := by
  have hPinvT : (P⁻¹).transpose = P⁻¹ := (isHermitian_real_iff P⁻¹).mp hP.inv.1
  have h : dotProduct v ((P⁻¹ * B * B.transpose * P⁻¹).mulVec v) =
      dotProduct (P⁻¹.mulVec v) ((B * B.transpose).mulVec (P⁻¹.mulVec v)) := by
    rw [Matrix.mul_assoc P⁻¹ B B.transpose, Matrix.mul_assoc P⁻¹ (B * B.transpose) P⁻¹]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [dotProduct_mulVec_transpose P⁻¹, hPinvT, dotProduct_comm]
  rw [h]
  exact dotProduct_mulVec_BBt_nonneg B (P⁻¹.mulVec v)

private lemma matrix_mul_inv_self_of_posDef {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) : P * P⁻¹ = 1 :=
  Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det P |>.mp hP.isUnit)

private lemma matrix_inv_mul_self_of_posDef {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) : P⁻¹ * P = 1 :=
  Matrix.nonsing_inv_mul P (Matrix.isUnit_iff_isUnit_det P |>.mp hP.isUnit)

-- Spectral orthogonal matrix U for any real symmetric matrix M : Matrix (Fin N) (Fin N) ℝ
private noncomputable def eigMat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k => (hM.eigenvectorBasis k).ofLp i

private lemma eigMat_transpose_mul_self {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    (eigMat hM).transpose * eigMat hM = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have horth := hM.eigenvectorBasis.orthonormal
  have hinner : inner ℝ (hM.eigenvectorBasis k) (hM.eigenvectorBasis l) =
      if k = l then (1 : ℝ) else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp [horth.1 k]
    · simp [hkl, horth.2 hkl]
  rw [← hinner]
  simp only [eigMat, Matrix.transpose_apply, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma eigMat_mul_transpose_self {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    eigMat hM * (eigMat hM).transpose = 1 := by
  have hdet : IsUnit (eigMat hM).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det (eigMat_transpose_mul_self hM)
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hinv : (eigMat hM).transpose = (eigMat hM)⁻¹ := by
    calc (eigMat hM).transpose = (eigMat hM).transpose * 1 := (Matrix.mul_one _).symm
      _ = (eigMat hM).transpose * (eigMat hM * (eigMat hM)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet]
      _ = ((eigMat hM).transpose * eigMat hM) * (eigMat hM)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (eigMat hM)⁻¹ := by rw [eigMat_transpose_mul_self hM, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv _ hdet]

private lemma eigMat_spectral_entry {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (i j : Fin N) :
    M i j = ∑ k : Fin N, hM.eigenvalues k * eigMat hM i k * eigMat hM j k := by
  have hMU : M * eigMat hM = eigMat hM * Matrix.diagonal hM.eigenvalues := by
    ext r k
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hmul := congrFun (hM.mulVec_eigenvectorBasis k) r
    simpa [Matrix.mulVec, dotProduct, eigMat, Pi.smul_apply, smul_eq_mul, mul_comm] using hmul
  have hM_eq : M = eigMat hM * Matrix.diagonal hM.eigenvalues * (eigMat hM).transpose := by
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * (eigMat hM * (eigMat hM).transpose) := by rw [eigMat_mul_transpose_self hM]
      _ = (M * eigMat hM) * (eigMat hM).transpose := (Matrix.mul_assoc _ _ _).symm
      _ = eigMat hM * Matrix.diagonal hM.eigenvalues * (eigMat hM).transpose := by rw [hMU]
  conv_lhs => rw [hM_eq]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

private lemma dotProduct_sum_smul_mulVec {N n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin N → ℝ) (w : Fin N → Fin n → ℝ) :
    dotProduct (∑ i : Fin N, a i • w i) (S.mulVec (∑ j : Fin N, a j • w j)) =
      ∑ i : Fin N, ∑ j : Fin N, (a i * a j) * dotProduct (w i) (S.mulVec (w j)) := by
  have hmul : ∀ (T : Finset (Fin N)),
      S.mulVec (∑ j ∈ T, a j • w j) = ∑ j ∈ T, a j • S.mulVec (w j) := by
    intro T; induction T using Finset.induction with
    | empty => simp [Matrix.mulVec_zero]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.mulVec_add, Matrix.mulVec_smul, ih]
  have hleft : ∀ (T : Finset (Fin N)) (v : Fin n → ℝ),
      dotProduct (∑ i ∈ T, a i • w i) v = ∑ i ∈ T, a i * dotProduct (w i) v := by
    intro T v; induction T using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, add_dotProduct, smul_dotProduct, smul_eq_mul, ih]
  have hright : ∀ (T : Finset (Fin N)) (u : Fin n → ℝ),
      dotProduct u (∑ j ∈ T, a j • S.mulVec (w j)) = ∑ j ∈ T, a j * dotProduct u (S.mulVec (w j)) := by
    intro T u; induction T using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, dotProduct_add, dotProduct_smul, smul_eq_mul, ih]
  rw [hmul, hleft]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hright, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

-- Kronecker quadratic form diagonalization: transforms ∑_i w_i^T S w_i and ∑_{i,j} M_{ij} w_i^T S w_j
private lemma spectral_sum_quadForm {N n : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (S : Matrix (Fin n) (Fin n) ℝ) (w : Fin N → Fin n → ℝ) :
    (∑ i : Fin N, dotProduct (w i) (S.mulVec (w i))) =
      ∑ k : Fin N,
        dotProduct (∑ i : Fin N, eigMat hM i k • w i)
          (S.mulVec (∑ i : Fin N, eigMat hM i k • w i)) := by
  have hUU : ∀ i j : Fin N, (∑ k : Fin N, eigMat hM i k * eigMat hM j k) = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun (eigMat_mul_transpose_self hM) i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  simp_rw [dotProduct_sum_smul_mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  trans (∑ j : Fin N, (∑ k : Fin N, eigMat hM i k * eigMat hM j k) * dotProduct (w i) (S.mulVec (w j)))
  · rw [Finset.sum_eq_single i]
    · rw [hUU i i, if_pos rfl, one_mul]
    · intro j _ hji; rw [hUU i j, if_neg hji.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  · refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

private lemma spectral_kron_quadForm {N n : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (S : Matrix (Fin n) (Fin n) ℝ) (w : Fin N → Fin n → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, M i j * dotProduct (w i) (S.mulVec (w j))) =
      ∑ k : Fin N,
        hM.eigenvalues k *
          dotProduct (∑ i : Fin N, eigMat hM i k • w i)
            (S.mulVec (∑ i : Fin N, eigMat hM i k • w i)) := by
  simp_rw [dotProduct_sum_smul_mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eigMat_spectral_entry hM i j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma eigenvectorBasis_dotProduct_self {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (k : Fin N) :
    dotProduct (hM.eigenvectorBasis k).ofLp (hM.eigenvectorBasis k).ofLp = 1 := by
  have h1 := hM.eigenvectorBasis.orthonormal.1 k
  have h2 : inner ℝ (hM.eigenvectorBasis k) (hM.eigenvectorBasis k) = 1 := by
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
  simpa only [star_trivial] using h2

-- Coercivity of positive definite matrices
private lemma posDef_exists_lower_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    ∃ c > 0, ∀ v : Fin n → ℝ, c * dotProduct v v ≤ dotProduct v (M.mulVec v) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, zero_lt_one, fun v => by simp [dotProduct]⟩
  · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hH := hM.1
    have hpos := (posDef_iff_dotProduct M).mp hM |>.2
    have heig_pos : ∀ k : Fin n, 0 < hH.eigenvalues k := by
      intro k
      let u : Fin n → ℝ := (hH.eigenvectorBasis k).ofLp
      have hu_norm : dotProduct u u = 1 := eigenvectorBasis_dotProduct_self hH k
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0] at hu_norm; simp at hu_norm
      have hlt := hpos u hu_ne
      rw [hH.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at hlt
      exact hlt
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => heig_pos k
    refine ⟨c, hc_pos, fun v => ?_⟩
    have hspec : dotProduct v (M.mulVec v) =
        ∑ k : Fin n, hH.eigenvalues k * (∑ i : Fin n, eigMat hH i k * v i) ^ 2 := by
      have h := spectral_kron_quadForm hH (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun i _ => v i)
      simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one] at h
      have hL : dotProduct v (M.mulVec v) = ∑ i : Fin n, ∑ j : Fin n, M i j * (v i * v j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hL, h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq]
    have hnorm : dotProduct v v =
        ∑ k : Fin n, (∑ i : Fin n, eigMat hH i k * v i) ^ 2 := by
      have h := spectral_sum_quadForm hH (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun i _ => v i)
      simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, sq] at h
      simpa [dotProduct, sq] using h
    rw [hspec, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le hH.eigenvalues (Finset.mem_univ k)) (sq_nonneg _)

private lemma posDef_quadForm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef)
    (v : Fin n → ℝ) : 0 ≤ dotProduct v (M.mulVec v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact le_of_lt (((posDef_iff_dotProduct M).mp hM).2 v hv)

-- Upper bound on quadratic form
private lemma matrix_quadForm_upper_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C > 0, ∀ v : Fin n → ℝ, dotProduct v (M.mulVec v) ≤ C * dotProduct v v := by
  let C : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |M i j|
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  refine ⟨C, hC, fun v => ?_⟩
  have hbound : ∀ i j : Fin n, v i * (M i j * v j) ≤ |M i j| * dotProduct v v := by
    intro i j
    have hi : (v i) ^ 2 ≤ dotProduct v v := by
      rw [dotProduct_self_eq_sum_sq]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
    have hj : (v j) ^ 2 ≤ dotProduct v v := by
      rw [dotProduct_self_eq_sum_sq]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
    have hprod : |v i * v j| ≤ dotProduct v v := by
      have h2 : 2 * |v i| * |v j| ≤ (v i) ^ 2 + (v j) ^ 2 := by
        nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      rw [abs_mul]; linarith
    calc v i * (M i j * v j) = M i j * (v i * v j) := by ring
      _ ≤ |M i j * (v i * v j)| := le_abs_self _
      _ = |M i j| * |v i * v j| := abs_mul _ _
      _ ≤ |M i j| * dotProduct v v := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  calc dotProduct v (M.mulVec v)
      = ∑ i : Fin n, ∑ j : Fin n, v i * (M i j * v j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * dotProduct v v :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j
    _ = (∑ i : Fin n, ∑ j : Fin n, |M i j|) * dotProduct v v := by
          simp_rw [← Finset.sum_mul]
    _ ≤ C * dotProduct v v :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (dotProduct_self_nonneg v)

-- Graph adjacency & Laplacian properties
private lemma adjMat_symm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i j : Fin N) :
    adjMat G i j = adjMat G j i := by
  simp only [adjMat, Matrix.of_apply, SimpleGraph.adj_comm]

private lemma adjMat_diag {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) :
    adjMat G i i = 0 := by
  simp [adjMat, G.irrefl]

private lemma adjMat_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i j : Fin N) :
    0 ≤ adjMat G i j := by
  simp only [adjMat, Matrix.of_apply]; split_ifs <;> norm_num

private lemma lapMat_isHermitian {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (lapMat G).IsHermitian := by
  rw [isHermitian_real_iff]
  ext i j
  simp only [Matrix.transpose_apply, lapMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [if_neg hji, if_neg hij, adjMat_symm]

private lemma lapMat_quadForm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : Fin N → ℝ) :
    dotProduct z ((lapMat G).mulVec z) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, adjMat G i j * (z i - z j) ^ 2 := by
  have h1 : dotProduct z ((lapMat G).mulVec z) =
      ∑ i : Fin N, ∑ j : Fin N, adjMat G i j * z i * (z i - z j) := by
    simp only [dotProduct, Matrix.mulVec, lapMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : (∑ j : Fin N, (if i = j then ∑ k : Fin N, adjMat G i k else -adjMat G i j) * z j) =
        (∑ k : Fin N, adjMat G i k) * z i - ∑ j : Fin N, adjMat G i j * z j := by
      have hi : (∑ j : Fin N, (if i = j then ∑ k : Fin N, adjMat G i k else -adjMat G i j) * z j) =
          (∑ k : Fin N, adjMat G i k) * z i +
          ∑ j ∈ Finset.univ.erase i, (-adjMat G i j) * z j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [if_pos rfl]
        congr 1
        refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      rw [hi]
      have hdiag : ∑ j : Fin N, adjMat G i j * z j =
          ∑ j ∈ Finset.univ.erase i, adjMat G i j * z j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), adjMat_diag, zero_mul, zero_add]
      rw [hdiag, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i : Fin N, ∑ j : Fin N, adjMat G i j * z i * (z i - z j)) =
      ∑ i : Fin N, ∑ j : Fin N, adjMat G i j * (-z j) * (z i - z j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [adjMat_symm G j i]; ring
  have h3 : 2 * dotProduct z ((lapMat G).mulVec z) =
      ∑ i : Fin N, ∑ j : Fin N, adjMat G i j * (z i - z j) ^ 2 := by
    calc 2 * dotProduct z ((lapMat G).mulVec z)
        = (∑ i : Fin N, ∑ j : Fin N, adjMat G i j * z i * (z i - z j)) +
          (∑ i : Fin N, ∑ j : Fin N, adjMat G i j * (-z j) * (z i - z j)) := by
            rw [h1, ← h2]; ring
      _ = ∑ i : Fin N, ∑ j : Fin N, adjMat G i j * (z i - z j) ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma lapMat_quadForm_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : Fin N → ℝ) : 0 ≤ dotProduct z ((lapMat G).mulVec z) := by
  rw [lapMat_quadForm]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (adjMat_nonneg G i j) (sq_nonneg _))

private lemma lapMat_const_of_quadForm_zero {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) (z : Fin N → ℝ)
    (h0 : dotProduct z ((lapMat G).mulVec z) = 0) :
    ∀ i j : Fin N, z i = z j := by
  rw [lapMat_quadForm] at h0
  have hsum0 : ∑ i : Fin N, ∑ j : Fin N, adjMat G i j * (z i - z j) ^ 2 = 0 := by linarith
  have hedge : ∀ i j : Fin N, G.Adj i j → z i = z j := by
    intro i j hadj
    have hi0 : (∑ j' : Fin N, adjMat G i j' * (z i - z j') ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => mul_nonneg (adjMat_nonneg G i' j') (sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    have hij0 : adjMat G i j * (z i - z j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        mul_nonneg (adjMat_nonneg G i j') (sq_nonneg _)).mp hi0 j (Finset.mem_univ j)
    simp only [adjMat, Matrix.of_apply, if_pos hadj, one_mul] at hij0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)
  intro i j
  rcases hG i j with ⟨p⟩
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hedge _ _ hadj).trans ih

private lemma lapMat_eig_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) : 0 ≤ (lapMat_isHermitian G).eigenvalues k := by
  let hL := lapMat_isHermitian G
  let u : Fin N → ℝ := (hL.eigenvectorBasis k).ofLp
  have hu_norm : dotProduct u u = 1 := eigenvectorBasis_dotProduct_self hL k
  have hnn := lapMat_quadForm_nonneg G u
  rw [hL.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at hnn
  exact hnn

private lemma lapMat_eig_zero_orth {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) (w : Fin N → Fin n → ℝ) (hsum : ∑ i : Fin N, w i = 0)
    (k : Fin N) (hk0 : (lapMat_isHermitian G).eigenvalues k = 0) :
    (∑ i : Fin N, eigMat (lapMat_isHermitian G) i k • w i) = 0 := by
  let hL := lapMat_isHermitian G
  let u : Fin N → ℝ := (hL.eigenvectorBasis k).ofLp
  have hquad0 : dotProduct u ((lapMat G).mulVec u) = 0 := by
    rw [hL.mulVec_eigenvectorBasis k, hk0, zero_smul, dotProduct_zero]
  have hconst := lapMat_const_of_quadForm_zero G hG u hquad0
  haveI : Nonempty (Fin N) := hG.nonempty
  obtain ⟨i₀⟩ := hG.nonempty
  have heq : ∀ i : Fin N, eigMat hL i k = u i₀ := fun i => hconst i i₀
  simp_rw [heq, ← Finset.smul_sum, hsum, smul_zero]

private lemma lapMat_pos_eig_exists_min {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∃ α > 0, ∀ k : Fin N, (lapMat_isHermitian G).eigenvalues k ≠ 0 →
      1 ≤ α * (lapMat_isHermitian G).eigenvalues k := by
  let hL := lapMat_isHermitian G
  let S := Finset.univ.filter fun k : Fin N => hL.eigenvalues k ≠ 0
  by_cases hS : S.Nonempty
  · let lamMin := S.inf' hS hL.eigenvalues
    have hmin_pos : 0 < lamMin := by
      rw [Finset.lt_inf'_iff hS]
      intro k hk
      have hne : hL.eigenvalues k ≠ 0 := (Finset.mem_filter.mp hk).2
      exact lt_of_le_of_ne (lapMat_eig_nonneg G k) hne.symm
    refine ⟨1 / lamMin, div_pos zero_lt_one hmin_pos, fun k hk => ?_⟩
    have hle : lamMin ≤ hL.eigenvalues k :=
      Finset.inf'_le hL.eigenvalues (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    rw [one_div_mul_eq_div, le_div_iff₀ hmin_pos, one_mul]
    exact hle
  · refine ⟨1, zero_lt_one, fun k hk => ?_⟩
    exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩ hS

private lemma lapMat_plus_diag_posDef {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) (d : Fin N → ℝ) (hd_nn : ∀ i, 0 ≤ d i) (hd_pos : ∃ i, 0 < d i) :
    (lapMat G + Matrix.diagonal d).PosDef := by
  rw [posDef_iff_dotProduct]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [isHermitian_real_iff, Matrix.transpose_add, Matrix.diagonal_transpose,
      (isHermitian_real_iff _).mp (lapMat_isHermitian G)]
  · have hsplit : dotProduct z ((lapMat G + Matrix.diagonal d).mulVec z) =
        dotProduct z ((lapMat G).mulVec z) + ∑ i : Fin N, d i * (z i) ^ 2 := by
      rw [Matrix.add_mulVec, dotProduct_add]
      congr 1
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have h1 : 0 ≤ dotProduct z ((lapMat G).mulVec z) := lapMat_quadForm_nonneg G z
    have h2 : 0 ≤ ∑ i : Fin N, d i * (z i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hd_nn i) (sq_nonneg _)
    by_contra hle
    push Not at hle
    have h10 : dotProduct z ((lapMat G).mulVec z) = 0 := by linarith
    have h20 : ∑ i : Fin N, d i * (z i) ^ 2 = 0 := by linarith
    have hconst := lapMat_const_of_quadForm_zero G hG z h10
    rcases hd_pos with ⟨i₀, hi₀⟩
    have hterm0 : d i₀ * (z i₀) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hd_nn i) (sq_nonneg _)).mp h20 i₀ (Finset.mem_univ i₀)
    have hzi₀ : z i₀ = 0 := by
      rcases mul_eq_zero.mp hterm0 with hd0 | hz0
      · linarith
      · exact sq_eq_zero_iff.mp hz0
    apply hz
    ext i
    rw [hconst i i₀, hzi₀]; rfl

-- Symmetric coupling identity (eq. 6 in 1109.3799v1):
-- ∑_{i ≠ j} w_{ij} (v_i - v_j)^T Γ (v_i - v_j) = 2 ∑_i ∑_j w_{ij} v_i^T Γ (v_i - v_j)
-- when w_{ij} = w_{ji}, w_{ii} = 0, Γ^T = Γ.
private lemma symm_edge_quad_eq {N n : ℕ} (w : Fin N → Fin N → ℝ)
    (hw_sym : ∀ i j, w i j = w j i) (hw_diag : ∀ i, w i i = 0)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.transpose = Γ) (v : Fin N → Fin n → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, w i j * dotProduct (v i - v j) (Γ.mulVec (v i - v j))) =
      2 * ∑ i : Fin N, ∑ j : Fin N, w i j * dotProduct (v i) (Γ.mulVec (v i - v j)) := by
  have hterm : ∀ i j : Fin N,
      dotProduct (v i - v j) (Γ.mulVec (v i - v j)) =
        dotProduct (v i) (Γ.mulVec (v i - v j)) + dotProduct (v j) (Γ.mulVec (v j - v i)) := by
    intro i j
    rw [sub_dotProduct]
    have hneg : -(dotProduct (v j) (Γ.mulVec (v i - v j))) =
        dotProduct (v j) (Γ.mulVec (v j - v i)) := by
      have : v j - v i = -(v i - v j) := by abel
      rw [this, Matrix.mulVec_neg, dotProduct_neg]
    linarith
  have h1 : (∑ i : Fin N, ∑ j : Fin N, w i j * dotProduct (v i - v j) (Γ.mulVec (v i - v j))) =
      (∑ i : Fin N, ∑ j : Fin N, w i j * dotProduct (v i) (Γ.mulVec (v i - v j))) +
      (∑ i : Fin N, ∑ j : Fin N, w i j * dotProduct (v j) (Γ.mulVec (v j - v i))) := by
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin N, ∑ j : Fin N, w i j * dotProduct (v j) (Γ.mulVec (v j - v i))) =
      ∑ i : Fin N, ∑ j : Fin N, w i j * dotProduct (v i) (Γ.mulVec (v i - v j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hw_sym j i]
  rw [h1, h2]; ring

-- Laplacian double-sum identity: ∑_i ∑_j a_{ij} v_i^T S (v_i - v_j) = ∑_i ∑_j L_{ij} v_i^T S v_j
private lemma adj_diff_eq_lap_sum {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin N → Fin n → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, adjMat G i j * dotProduct (v i) (S.mulVec (v i - v j))) =
      ∑ i : Fin N, ∑ j : Fin N, lapMat G i j * dotProduct (v i) (S.mulVec (v j)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL : (∑ j : Fin N, adjMat G i j * dotProduct (v i) (S.mulVec (v i - v j))) =
      (∑ k : Fin N, adjMat G i k) * dotProduct (v i) (S.mulVec (v i)) -
      ∑ j : Fin N, adjMat G i j * dotProduct (v i) (S.mulVec (v j)) := by
    simp_rw [Matrix.mulVec_sub, dotProduct_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hL]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : lapMat G i i = ∑ k : Fin N, adjMat G i k := by simp [lapMat]
  rw [hdiag]
  have hrest : ∑ j ∈ Finset.univ.erase i, lapMat G i j * dotProduct (v i) (S.mulVec (v j)) =
      -(∑ j : Fin N, adjMat G i j * dotProduct (v i) (S.mulVec (v j))) := by
    have h0 : ∑ j : Fin N, adjMat G i j * dotProduct (v i) (S.mulVec (v j)) =
        ∑ j ∈ Finset.univ.erase i, adjMat G i j * dotProduct (v i) (S.mulVec (v j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), adjMat_diag, zero_mul, zero_add]
    rw [h0, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [lapMat, hne]
  rw [hrest, sub_eq_add_neg]

-- ============================================================================
-- Part 3: Shared Calculus & Zero-Integral MVT Barbalat Engine
-- ============================================================================

private lemma continuousOn_Icc_of_hasDerivAt_Ici {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → ∃ f', HasDerivAt f f' t) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn f (Set.Icc a b) := by
  intro x hx
  rcases hf x (le_trans ha hx.1) with ⟨f', hdx⟩
  exact hdx.continuousAt.continuousWithinAt

private lemma antitone_Ici_of_hasDerivAt_nonpos {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → ∃ f', HasDerivAt f f' t ∧ f' ≤ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : f b ≤ f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc a b) :=
      continuousOn_Icc_of_hasDerivAt_Ici (fun t ht => let ⟨f', hd, _⟩ := hf t ht; ⟨f', hd⟩) ha
    let f' : ℝ → ℝ := fun t => if h : 0 ≤ t then Classical.choose (hf t h) else 0
    have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha (le_of_lt hx.1)
      dsimp only [f']; rw [dif_pos hx0]
      exact (Classical.choose_spec (hf x hx0)).1
    rcases exists_hasDerivAt_eq_slope f f' hlt hcont hderiv with ⟨c, hc, hslope⟩
    have hc0 : 0 ≤ c := le_trans ha (le_of_lt hc.1)
    have hfc_le : f' c ≤ 0 := by
      dsimp only [f']; rw [dif_pos hc0]
      exact (Classical.choose_spec (hf c hc0)).2
    have hdiv_le : (f b - f a) / (b - a) ≤ 0 := by rw [← hslope]; exact hfc_le
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hsub_le : f b - f a ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hdiv_le (le_of_lt hba)
      rwa [div_mul_cancel₀ _ (ne_of_gt hba)] at this
    linarith

private lemma monotone_Ici_of_hasDerivAt_nonneg {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → ∃ f', HasDerivAt f f' t ∧ 0 ≤ f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : f a ≤ f b := by
  have hneg : ∀ t : ℝ, 0 ≤ t → ∃ g', HasDerivAt (fun s => -f s) g' t ∧ g' ≤ 0 := by
    intro t ht
    rcases hf t ht with ⟨f', hd, hnn⟩
    exact ⟨-f', hd.neg, by linarith⟩
  have := antitone_Ici_of_hasDerivAt_nonpos hneg ha hab
  linarith

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f 0 t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have h1 := antitone_Ici_of_hasDerivAt_nonpos (fun s hs => ⟨0, hf s hs, le_rfl⟩) le_rfl ht
  have h2 := monotone_Ici_of_hasDerivAt_nonneg (fun s hs => ⟨0, hf s hs, le_rfl⟩) le_rfl ht
  linarith

private lemma tendsto_of_monotone_bddAbove {f : ℝ → ℝ}
    (hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ f b)
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → f t ≤ B) :
    ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := by
  let S : Set ℝ := f '' Set.Ici 0
  have hSne : S.Nonempty := ⟨f 0, 0, show (0 : ℝ) ≤ 0 from le_rfl, rfl⟩
  have hSbdd : BddAbove S := by
    rcases hbdd with ⟨B, hB⟩
    exact ⟨B, by rintro y ⟨t, ht, rfl⟩; exact hB t ht⟩
  refine ⟨sSup S, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : sSup S - ε < sSup S := by linarith
  rcases (lt_csSup_iff hSbdd hSne).mp hlt with ⟨y, ⟨T, hT0, rfl⟩, hy⟩
  refine ⟨T, fun t ht => ?_⟩
  rw [Real.dist_eq]
  have hle : f t ≤ sSup S := le_csSup hSbdd ⟨t, le_trans hT0 ht, rfl⟩
  have hge : f T ≤ f t := hmono T t hT0 ht
  rw [abs_lt]
  constructor <;> linarith

-- Zero-integral MVT Barbalat lemma
private lemma barbalat_mvt {V g : ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hV_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ V t)
    (hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t)
    (hV_deriv : ∀ t : ℝ, 0 ≤ t → ∃ v', HasDerivAt V v' t ∧ v' ≤ -ε * g t)
    (hg_deriv : ∀ t : ℝ, 0 ≤ t → ∃ g', HasDerivAt g g' t ∧ -M ≤ g') :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  by_contra hnot
  push Not at hnot
  have hfreq : ∀ T : ℝ, 0 ≤ T → ∃ t ≥ T, δ ≤ g t := by
    intro T hT
    rcases hnot T with ⟨t, htT, hdist⟩
    refine ⟨t, htT, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn t (le_trans hT htT))] at hdist
    exact hdist
  let h : ℝ := δ / (2 * M)
  have hh_pos : 0 < h := div_pos hδ (by linarith)
  have hV_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → V b ≤ V a := fun a b ha hab =>
    antitone_Ici_of_hasDerivAt_nonpos (fun t ht => by
      rcases hV_deriv t ht with ⟨v', hdv, hle⟩
      exact ⟨v', hdv, le_trans hle (by nlinarith [hg_nn t ht])⟩) ha hab
  -- Build strictly spaced sequence t_k with g (t_k) ≥ δ and t_{k+1} ≥ t_k + h
  have hstep_seq : ∀ T : ℝ, 0 ≤ T → ∃ t ≥ T, 0 ≤ t ∧ δ ≤ g t := fun T hT => by
    rcases hfreq T hT with ⟨t, htT, hgt⟩
    exact ⟨t, htT, le_trans hT htT, hgt⟩
  let seq : ℕ → { t : ℝ // 0 ≤ t ∧ δ ≤ g t } := fun k =>
    Nat.recOn k
      (let h0 := hstep_seq 0 le_rfl; ⟨Classical.choose h0, (Classical.choose_spec h0).2⟩)
      (fun _ prev =>
        let hk := hstep_seq (prev.1 + h) (by linarith [prev.2.1])
        ⟨Classical.choose hk, (Classical.choose_spec hk).2⟩)
  have hseq_step : ∀ k : ℕ, (seq k).1 + h ≤ (seq (k + 1)).1 := by
    intro k
    dsimp only [seq]
    exact (Classical.choose_spec (hstep_seq ((seq k).1 + h) (by linarith [(seq k).2.1]))).1
  -- On each interval [seq k, seq k + h], V drops by at least ε * δ^2 / (4 * M)
  have hV_drop : ∀ k : ℕ, V ((seq (k + 1)).1) ≤ V ((seq k).1) - ε * δ ^ 2 / (4 * M) := by
    intro k
    let a := (seq k).1
    have ha0 : 0 ≤ a := (seq k).2.1
    have hga : δ ≤ g a := (seq k).2.2
    -- Lower bound g s ≥ δ / 2 for s ∈ [a, a + h]
    have hg_lb : ∀ s ∈ Set.Ioo a (a + h), δ / 2 ≤ g s := by
      intro s hs
      have hcont_g : ContinuousOn g (Set.Icc a s) :=
        continuousOn_Icc_of_hasDerivAt_Ici (fun t ht => let ⟨g', hd, _⟩ := hg_deriv t ht; ⟨g', hd⟩) ha0
      let g' : ℝ → ℝ := fun t => if ht : 0 ≤ t then Classical.choose (hg_deriv t ht) else 0
      have hdg : ∀ x ∈ Set.Ioo a s, HasDerivAt g (g' x) x := by
        intro x hx
        have hx0 : 0 ≤ x := le_trans ha0 (le_of_lt hx.1)
        dsimp only [g']; rw [dif_pos hx0]
        exact (Classical.choose_spec (hg_deriv x hx0)).1
      rcases exists_hasDerivAt_eq_slope g g' hs.1 hcont_g hdg with ⟨c, hc, hslope⟩
      have hc0 : 0 ≤ c := le_trans ha0 (le_of_lt hc.1)
      have hgc : -M ≤ g' c := by
        dsimp only [g']; rw [dif_pos hc0]
        exact (Classical.choose_spec (hg_deriv c hc0)).2
      have hdiv : -M ≤ (g s - g a) / (s - a) := by rw [← hslope]; exact hgc
      have hsa : 0 < s - a := sub_pos.mpr hs.1
      have hsub : -M * (s - a) ≤ g s - g a := by
        have := mul_le_mul_of_nonneg_right hdiv (le_of_lt hsa)
        rwa [div_mul_cancel₀ _ (ne_of_gt hsa)] at this
      have hMh : M * h = δ / 2 := by
        dsimp only [h]
        field_simp [ne_of_gt hM]
      nlinarith [hs.2]
    -- Apply MVT to V on [a, a + h]
    have hcont_V : ContinuousOn V (Set.Icc a (a + h)) :=
      continuousOn_Icc_of_hasDerivAt_Ici (fun t ht => let ⟨v', hd, _⟩ := hV_deriv t ht; ⟨v', hd⟩) ha0
    let v' : ℝ → ℝ := fun t => if ht : 0 ≤ t then Classical.choose (hV_deriv t ht) else 0
    have hdv : ∀ x ∈ Set.Ioo a (a + h), HasDerivAt V (v' x) x := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha0 (le_of_lt hx.1)
      dsimp only [v']; rw [dif_pos hx0]
      exact (Classical.choose_spec (hV_deriv x hx0)).1
    rcases exists_hasDerivAt_eq_slope V v' (by linarith : a < a + h) hcont_V hdv with ⟨c, hc, hslope⟩
    have hc0 : 0 ≤ c := le_trans ha0 (le_of_lt hc.1)
    have hvc : v' c ≤ -ε * g c := by
      dsimp only [v']; rw [dif_pos hc0]
      exact (Classical.choose_spec (hV_deriv c hc0)).2
    have hvc2 : v' c ≤ -ε * (δ / 2) := le_trans hvc (by nlinarith [hg_lb c hc])
    have hdiv : (V (a + h) - V a) / h ≤ -ε * (δ / 2) := by
      have h1 : (V (a + h) - V a) / (a + h - a) ≤ -ε * (δ / 2) := by rw [← hslope]; exact hvc2
      have h2 : a + h - a = h := by ring
      rwa [h2] at h1
    have hdrop1 : V (a + h) ≤ V a - ε * δ ^ 2 / (4 * M) := by
      have h1 : V (a + h) - V a ≤ (-ε * (δ / 2)) * h := by
        have := mul_le_mul_of_nonneg_right hdiv (le_of_lt hh_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hh_pos)] at this
      have h2 : (-ε * (δ / 2)) * h = -(ε * δ ^ 2 / (4 * M)) := by
        dsimp only [h]
        field_simp [ne_of_gt hM]; ring
      linarith
    have hdrop2 : V ((seq (k + 1)).1) ≤ V (a + h) :=
      hV_anti (a + h) (seq (k + 1)).1 (by linarith) (hseq_step k)
    linarith
  have hV_ind : ∀ k : ℕ, V ((seq k).1) ≤ V ((seq 0).1) - (k : ℝ) * (ε * δ ^ 2 / (4 * M)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hk := hV_drop k
      push_cast
      linarith
  have hstep_pos : 0 < ε * δ ^ 2 / (4 * M) := div_pos (mul_pos hε (sq_pos_of_pos hδ)) (by linarith)
  rcases exists_nat_gt (V ((seq 0).1) / (ε * δ ^ 2 / (4 * M))) with ⟨K, hK⟩
  have hKmul : V ((seq 0).1) < (K : ℝ) * (ε * δ ^ 2 / (4 * M)) :=
    (div_lt_iff₀ hstep_pos).mp hK
  have hneg : V ((seq K).1) < 0 := by linarith [hV_ind K]
  linarith [hV_nn (seq K).1 (seq K).2.1]

-- Derivative of quadratic form v(t)^T M v(t) for symmetric M
private lemma hasDerivAt_quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = M)
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => dotProduct (v s) (M.mulVec (v s)))
      (2 * dotProduct (v t) (M.mulVec v')) t := by
  have hcoord : ∀ a : Fin n, HasDerivAt (fun s => v s a) (v' a) t := fun a =>
    (hasDerivAt_pi.mp hv) a
  have hterm : ∀ a b : Fin n,
      HasDerivAt (fun s => v s a * (M a b * v s b))
        (v' a * (M a b * v t b) + v t a * (M a b * v' b)) t := fun a b => by
    have h2 : HasDerivAt (fun s => M a b * v s b) (M a b * v' b) t :=
      (hcoord b).const_mul (M a b)
    exact (hcoord a).mul h2
  have hsum : HasDerivAt (fun s => ∑ a : Fin n, ∑ b : Fin n, v s a * (M a b * v s b))
      (∑ a : Fin n, ∑ b : Fin n, (v' a * (M a b * v t b) + v t a * (M a b * v' b))) t :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => hterm a b
  have hfun : (fun s => dotProduct (v s) (M.mulVec (v s))) =
      (fun s => ∑ a : Fin n, ∑ b : Fin n, v s a * (M a b * v s b)) := by
    ext s; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hval : (∑ a : Fin n, ∑ b : Fin n, (v' a * (M a b * v t b) + v t a * (M a b * v' b))) =
      2 * dotProduct (v t) (M.mulVec v') := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ a : Fin n, ∑ b : Fin n, v' a * (M a b * v t b)) = dotProduct v' (M.mulVec (v t)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h2 : (∑ a : Fin n, ∑ b : Fin n, v t a * (M a b * v' b)) = dotProduct (v t) (M.mulVec v') := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [h1, h2, dotProduct_mulVec_comm_symm M hM v' (v t)]; ring
  rw [hfun, ← hval]
  exact hsum

private lemma hasDerivAt_dotProduct_self {n : ℕ} {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => dotProduct (v s) (v s)) (2 * dotProduct (v t) v') t := by
  have h := hasDerivAt_quadForm (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.transpose_one hv
  simpa only [Matrix.one_mulVec] using h

private lemma hasDerivAt_sq_shifted {f : ℝ → ℝ} {f' α κ : ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s - α) ^ 2 / (2 * κ)) ((f t - α) / κ * f') t := by
  have h1 : HasDerivAt (fun s => f s - α) f' t := hf.sub_const α
  have h2 : HasDerivAt (fun s => (f s - α) ^ 2) (2 * (f t - α) ^ (2 - 1) * f') t := h1.pow 2
  have h3 : HasDerivAt (fun s => (f s - α) ^ 2 / (2 * κ))
      ((2 * (f t - α) ^ (2 - 1) * f') / (2 * κ)) t := h2.div_const (2 * κ)
  convert h3 using 1
  simp only [Nat.reduceSub, pow_one]
  by_cases hκ : κ = 0
  · simp [hκ]
  · field_simp [hκ]

private lemma hasDerivAt_sq_shifted_no_half {f : ℝ → ℝ} {f' α κ : ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s - α) ^ 2 / κ) (2 * (f t - α) / κ * f') t := by
  have h1 : HasDerivAt (fun s => f s - α) f' t := hf.sub_const α
  have h2 : HasDerivAt (fun s => (f s - α) ^ 2) (2 * (f t - α) ^ (2 - 1) * f') t := h1.pow 2
  have h3 : HasDerivAt (fun s => (f s - α) ^ 2 / κ)
      ((2 * (f t - α) ^ (2 - 1) * f') / κ) t := h2.div_const κ
  convert h3 using 1
  simp only [Nat.reduceSub, pow_one]
  ring

private lemma euclidNorm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  dsimp only [euclidNorm]
  have h1 : 0 ≤ ∑ k : Fin n, (u k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h2 : 0 ≤ ∑ k : Fin n, (v k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hcs : (∑ k : Fin n, u k * v k) ^ 2 ≤ (∑ k : Fin n, (u k) ^ 2) * (∑ k : Fin n, (v k) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hcs_sqrt : ∑ k : Fin n, u k * v k ≤ Real.sqrt (∑ k : Fin n, (u k) ^ 2) * Real.sqrt (∑ k : Fin n, (v k) ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : ∑ k : Fin n, ((u + v) k) ^ 2 ≤
      (Real.sqrt (∑ k : Fin n, (u k) ^ 2) + Real.sqrt (∑ k : Fin n, (v k) ^ 2)) ^ 2 := by
    have hexp : ∑ k : Fin n, ((u + v) k) ^ 2 =
        (∑ k : Fin n, (u k) ^ 2) + 2 * (∑ k : Fin n, u k * v k) + (∑ k : Fin n, (v k) ^ 2) := by
      simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      ring_nf
    rw [hexp, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

private lemma euclidNorm_neg {n : ℕ} (u : Fin n → ℝ) : euclidNorm (-u) = euclidNorm u := by
  simp [euclidNorm]

private lemma tendsto_euclidNorm_of_sq_tendsto_zero {n : ℕ} {v : ℝ → Fin n → ℝ}
    (h : Filter.Tendsto (fun t => dotProduct (v t) (v t)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => euclidNorm (v t)) Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun t => Real.sqrt (dotProduct (v t) (v t))) Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt
  simpa only [euclidNorm, ← dotProduct_self_eq_sum_sq] using hsqrt

private lemma tendsto_euclidNorm_diff_of_sum_sq {N n : ℕ} {e : Fin N → ℝ → Fin n → ℝ}
    (hsum : Filter.Tendsto (fun t => ∑ i : Fin N, dotProduct (e i t) (e i t)) Filter.atTop (nhds 0))
    (i j : Fin N) :
    Filter.Tendsto (fun t => euclidNorm (e i t - e j t)) Filter.atTop (nhds 0) := by
  have hsingle : ∀ k : Fin N, Filter.Tendsto (fun t => euclidNorm (e k t)) Filter.atTop (nhds 0) := by
    intro k
    refine tendsto_euclidNorm_of_sq_tendsto_zero ?_
    refine squeeze_zero (fun t => dotProduct_self_nonneg (e k t)) (fun t => ?_) hsum
    exact Finset.single_le_sum (fun m _ => dotProduct_self_nonneg (e m t)) (Finset.mem_univ k)
  refine squeeze_zero (fun t => Real.sqrt_nonneg _) (fun t => ?_)
    (by simpa using (hsingle i).add (hsingle j))
  calc euclidNorm (e i t - e j t) = euclidNorm (e i t + (-e j t)) := by rw [sub_eq_add_neg]
    _ ≤ euclidNorm (e i t) + euclidNorm (-e j t) := euclidNorm_add_le _ _
    _ = euclidNorm (e i t) + euclidNorm (e j t) := by rw [euclidNorm_neg]

private lemma abs_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hv : ∀ b : Fin n, |v b| ≤ R) (a : Fin n) :
    |M.mulVec v a| ≤ (∑ r : Fin n, ∑ b : Fin n, |M r b|) * R := by
  simp only [Matrix.mulVec, dotProduct]
  have hrow : ∑ b : Fin n, |M a b| ≤ ∑ r : Fin n, ∑ b : Fin n, |M r b| :=
    Finset.single_le_sum (f := fun r => ∑ b : Fin n, |M r b|)
      (fun r _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
  calc |∑ b : Fin n, M a b * v b|
      ≤ ∑ b : Fin n, |M a b * v b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Fin n, |M a b| * R := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv b) (abs_nonneg _)
    _ = (∑ b : Fin n, |M a b|) * R := by rw [← Finset.sum_mul]
    _ ≤ (∑ r : Fin n, ∑ b : Fin n, |M r b|) * R := mul_le_mul_of_nonneg_right hrow hR

private lemma abs_sum_two_dotProduct_le {N n : ℕ} (u v : Fin N → Fin n → ℝ) {Ru Rv : ℝ}
    (hRu : 0 ≤ Ru) (hu : ∀ i a, |u i a| ≤ Ru) (hv : ∀ i a, |v i a| ≤ Rv) :
    |∑ i : Fin N, 2 * dotProduct (u i) (v i)| ≤ 2 * (N : ℝ) * (n : ℝ) * Ru * Rv := by
  calc |∑ i : Fin N, 2 * dotProduct (u i) (v i)|
      ≤ ∑ i : Fin N, |2 * dotProduct (u i) (v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, 2 * ((n : ℝ) * Ru * Rv) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hdot : |dotProduct (u i) (v i)| ≤ (n : ℝ) * Ru * Rv := by
          simp only [dotProduct]
          calc |∑ a : Fin n, u i a * v i a|
              ≤ ∑ a : Fin n, |u i a * v i a| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _a : Fin n, Ru * Rv := Finset.sum_le_sum fun a _ => by
                rw [abs_mul]; exact mul_le_mul (hu i a) (hv i a) (abs_nonneg _) hRu
            _ = (n : ℝ) * Ru * Rv := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        linarith
    _ = 2 * (N : ℝ) * (n : ℝ) * Ru * Rv := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

-- ============================================================================
-- Part 4: Proofs of claim_1 (Lemma 1), claim_2 (Theorem 1),
--         Refutation of claim_3 (Theorem 2), and Proof of claim_4 (Theorem 3)
-- ============================================================================

-- Shared algebraic core for the linear LMI quadratic form:
-- 2 ∑_i e_i^T P⁻¹ A e_i - 2 α ∑_i ∑_j L_{ij} e_i^T Γ e_j ≤ -δ ∑_i ‖e_i‖²
-- whenever ∑_i e_i = 0, P > 0, -(AP + PA^T - 2 BB^T) > 0, and α λ_k ≥ 1 for all λ_k ≠ 0.
private lemma linear_lmi_quad_bound {N n p : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hLMI : (-(A * P + P * A.transpose - (2 : ℝ) • (B * B.transpose))).PosDef)
    (α : ℝ) (hα : ∀ k : Fin N, (lapMat_isHermitian G).eigenvalues k ≠ 0 →
      1 ≤ α * (lapMat_isHermitian G).eigenvalues k) :
    ∃ δ > 0, ∀ (e : Fin N → Fin n → ℝ), (∑ i : Fin N, e i = 0) →
      2 * (∑ i : Fin N, dotProduct (e i) ((P⁻¹ * A).mulVec (e i))) -
      2 * α * (∑ i : Fin N, ∑ j : Fin N,
        lapMat G i j * dotProduct (e i) ((P⁻¹ * B * B.transpose * P⁻¹).mulVec (e j))) ≤
      -δ * ∑ i : Fin N, dotProduct (e i) (e i) := by
  have hPT : P.transpose = P := (isHermitian_real_iff P).mp hP.1
  have hPinvT : (P⁻¹).transpose = P⁻¹ := (isHermitian_real_iff P⁻¹).mp hP.inv.1
  have hPPinv : P * P⁻¹ = 1 := matrix_mul_inv_self_of_posDef P hP
  have hPinvP : P⁻¹ * P = 1 := matrix_inv_mul_self_of_posDef P hP
  rcases posDef_exists_lower_bound _ hLMI with ⟨cL, hcL_pos, hcL⟩
  rcases posDef_exists_lower_bound (P⁻¹ * P⁻¹) (by
    rw [posDef_iff_dotProduct]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [isHermitian_real_iff, Matrix.transpose_mul, hPinvT]
    · have h : dotProduct v ((P⁻¹ * P⁻¹).mulVec v) = dotProduct (P⁻¹.mulVec v) (P⁻¹.mulVec v) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose P⁻¹, hPinvT]
      rw [h]
      have hne : P⁻¹.mulVec v ≠ 0 := by
        intro h0
        apply hv
        have := congrArg (P.mulVec) h0
        rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have hpos : 0 < ∑ k : Fin n, (P⁻¹.mulVec v k) ^ 2 := by
        have hex : ∃ k : Fin n, P⁻¹.mulVec v k ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨k, hk⟩
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hk)
          (Finset.single_le_sum (fun m _ => sq_nonneg _) (Finset.mem_univ k))
      rwa [dotProduct_self_eq_sum_sq]) with ⟨cP2, hcP2_pos, hcP2⟩
  refine ⟨cL * cP2, mul_pos hcL_pos hcP2_pos, fun e he_sum => ?_⟩
  let et : Fin N → Fin n → ℝ := fun i => P⁻¹.mulVec (e i)
  have het_sum : ∑ i : Fin N, et i = 0 := by
    have hmul_sum : ∀ (S : Finset (Fin N)),
        ∑ i ∈ S, P⁻¹.mulVec (e i) = P⁻¹.mulVec (∑ i ∈ S, e i) := by
      intro S; induction S using Finset.induction with
      | empty => simp [Matrix.mulVec_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]
    change ∑ i : Fin N, P⁻¹.mulVec (e i) = 0
    rw [hmul_sum, he_sum, Matrix.mulVec_zero]
  -- Rewrite first sum in terms of et
  have h1 : 2 * (∑ i : Fin N, dotProduct (e i) ((P⁻¹ * A).mulVec (e i))) =
      ∑ i : Fin N, dotProduct (et i) ((A * P + P * A.transpose).mulVec (et i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he_eq : e i = P.mulVec (et i) := by
      dsimp only [et]; rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
    have hA1 : dotProduct (e i) ((P⁻¹ * A).mulVec (e i)) = dotProduct (et i) ((A * P).mulVec (et i)) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose P⁻¹, hPinvT, dotProduct_comm]
      change dotProduct (et i) (A.mulVec (e i)) = _
      rw [he_eq, Matrix.mulVec_mulVec]
    have hA2 : dotProduct (et i) ((P * A.transpose).mulVec (et i)) = dotProduct (et i) ((A * P).mulVec (et i)) := by
      rw [dotProduct_mulVec_transpose (P * A.transpose), Matrix.transpose_mul, Matrix.transpose_transpose, hPT]
    rw [Matrix.add_mulVec, dotProduct_add, hA1, hA2]; ring
  -- Rewrite second sum in terms of et
  have h2 : (∑ i : Fin N, ∑ j : Fin N,
      lapMat G i j * dotProduct (e i) ((P⁻¹ * B * B.transpose * P⁻¹).mulVec (e j))) =
      ∑ i : Fin N, ∑ j : Fin N,
        lapMat G i j * dotProduct (et i) ((B * B.transpose).mulVec (et j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    dsimp only [et]
    rw [Matrix.mul_assoc P⁻¹ B B.transpose, Matrix.mul_assoc P⁻¹ (B * B.transpose) P⁻¹,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_transpose P⁻¹, hPinvT, dotProduct_comm]
  rw [h1, h2]
  -- Diagonalize via eigMat (lapMat_isHermitian G)
  let hL := lapMat_isHermitian G
  let ξ : Fin N → Fin n → ℝ := fun k => ∑ i : Fin N, eigMat hL i k • et i
  rw [spectral_sum_quadForm hL (A * P + P * A.transpose) et,
      spectral_kron_quadForm hL (B * B.transpose) et,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ k : Fin N,
      dotProduct (ξ k) ((A * P + P * A.transpose).mulVec (ξ k)) -
      2 * α * (hL.eigenvalues k * dotProduct (ξ k) ((B * B.transpose).mulVec (ξ k))) ≤
      -cL * dotProduct (ξ k) (ξ k) := by
    intro k
    by_cases hk0 : hL.eigenvalues k = 0
    · have hξ0 : ξ k = 0 := lapMat_eig_zero_orth G hG et het_sum k hk0
      simp [hξ0]
    · have hαk : 1 ≤ α * hL.eigenvalues k := hα k hk0
      have hBB : 0 ≤ dotProduct (ξ k) ((B * B.transpose).mulVec (ξ k)) :=
        dotProduct_mulVec_BBt_nonneg B (ξ k)
      have hlmi_k := hcL (ξ k)
      have hlmi_exp : dotProduct (ξ k) ((-(A * P + P * A.transpose - (2 : ℝ) • (B * B.transpose))).mulVec (ξ k)) =
          -(dotProduct (ξ k) ((A * P + P * A.transpose).mulVec (ξ k)) -
            2 * dotProduct (ξ k) ((B * B.transpose).mulVec (ξ k))) := by
        simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.sub_mulVec, dotProduct_sub,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hlmi_exp] at hlmi_k
      nlinarith
  have hsum_le : (∑ k : Fin N,
      (dotProduct (ξ k) ((A * P + P * A.transpose).mulVec (ξ k)) -
        2 * α * (hL.eigenvalues k * dotProduct (ξ k) ((B * B.transpose).mulVec (ξ k))))) ≤
      ∑ k : Fin N, (-cL) * dotProduct (ξ k) (ξ k) :=
    Finset.sum_le_sum fun k _ => hterm_le k
  have hξ_norm : ∑ k : Fin N, dotProduct (ξ k) (ξ k) = ∑ i : Fin N, dotProduct (et i) (et i) := by
    have h := spectral_sum_quadForm hL (1 : Matrix (Fin n) (Fin n) ℝ) et
    simpa only [Matrix.one_mulVec] using h.symm
  have het_norm : cP2 * (∑ i : Fin N, dotProduct (e i) (e i)) ≤ ∑ i : Fin N, dotProduct (et i) (et i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hcP2 (e i)
    have heq : dotProduct (e i) ((P⁻¹ * P⁻¹).mulVec (e i)) = dotProduct (et i) (et i) := by
      dsimp only [et]
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose P⁻¹, hPinvT]
    rwa [heq] at h
  calc (∑ k : Fin N,
        (dotProduct (ξ k) ((A * P + P * A.transpose).mulVec (ξ k)) -
          2 * α * (hL.eigenvalues k * dotProduct (ξ k) ((B * B.transpose).mulVec (ξ k)))))
      ≤ ∑ k : Fin N, (-cL) * dotProduct (ξ k) (ξ k) := hsum_le
    _ = -cL * ∑ k : Fin N, dotProduct (ξ k) (ξ k) := by rw [← Finset.mul_sum]
    _ = -cL * ∑ i : Fin N, dotProduct (et i) (et i) := by rw [hξ_norm]
    _ ≤ -cL * (cP2 * ∑ i : Fin N, dotProduct (e i) (e i)) := by nlinarith
    _ = -(cL * cP2) * ∑ i : Fin N, dotProduct (e i) (e i) := by ring

-- Proof of claim_1 (Lemma 1: static consensus protocol)
theorem prove_claim_1 : claim_1 := by
  intro N n p G _ hG A B P hP hLMI lam₂ c hlam₂ hc x hx_ode
  haveI : Nonempty (Fin N) := hG.nonempty
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hG.nonempty |>.trans_eq (Fintype.card_fin N))
  have hPinvT : (P⁻¹).transpose = P⁻¹ := (isHermitian_real_iff P⁻¹).mp hP.inv.1
  -- Show lam₂ > 0 and c * λ_k ≥ 1 for all nonzero eigenvalues λ_k of lapMat G
  have hlam₂_pos : 0 < lam₂ := by
    rcases hlam₂.2.1 with ⟨v, hv, hMv⟩
    have hnn := lapMat_quadForm_nonneg G v
    rw [hMv, dotProduct_smul, smul_eq_mul] at hnn
    have hvv : 0 < dotProduct v v := by
      rw [dotProduct_self_eq_sum_sq]
      have hex : ∃ k : Fin N, v k ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
      rcases hex with ⟨k, hk⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hk)
        (Finset.single_le_sum (fun m _ => sq_nonneg _) (Finset.mem_univ k))
    have hge : 0 ≤ lam₂ := by nlinarith
    exact lt_of_le_of_ne hge hlam₂.1.symm
  have hc_eig : ∀ k : Fin N, (lapMat_isHermitian G).eigenvalues k ≠ 0 →
      1 ≤ c * (lapMat_isHermitian G).eigenvalues k := by
    intro k hk
    let hL := lapMat_isHermitian G
    let u : Fin N → ℝ := (hL.eigenvectorBasis k).ofLp
    have hu_ne : u ≠ 0 := by
      intro h0
      have h3 : dotProduct u u = 1 := eigenvectorBasis_dotProduct_self hL k
      rw [h0] at h3; simp at h3
    have hle : lam₂ ≤ hL.eigenvalues k := hlam₂.2.2 _ hk ⟨u, hu_ne, hL.mulVec_eigenvectorBasis k⟩
    have h1 : 1 ≤ c * lam₂ := by
      have := mul_le_mul_of_nonneg_right hc (le_of_lt hlam₂_pos)
      rwa [one_div_mul_cancel (ne_of_gt hlam₂_pos)] at this
    have hc_pos : 0 < c := lt_of_lt_of_le (div_pos zero_lt_one hlam₂_pos) hc
    nlinarith
  -- Consensus error e_i(t) = x_i(t) - x̄(t)
  let xbar : ℝ → Fin n → ℝ := fun t => ((N : ℝ)⁻¹) • ∑ j : Fin N, x j t
  let e : Fin N → ℝ → Fin n → ℝ := fun i t => x i t - xbar t
  have he_sum : ∀ t : ℝ, ∑ i : Fin N, e i t = 0 := by
    intro t
    dsimp only [e, xbar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (ne_of_gt hN_pos), one_smul, sub_self]
  have he_diff : ∀ (i j : Fin N) (t : ℝ), x i t - x j t = e i t - e j t := fun i j t => by
    dsimp only [e]; abel
  -- Derivative of xbar: x̄'(t) = A x̄(t) (coupling terms cancel by symmetry of adjMat G)
  have hxbar_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt xbar (A.mulVec (xbar t)) t := by
    intro t ht
    have hsum_d : HasDerivAt (fun s => ∑ j : Fin N, x j s)
        (∑ j : Fin N, (A.mulVec (x j t) +
          B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec (∑ k : Fin N, adjMat G j k • (x j t - x k t))))) t :=
      HasDerivAt.fun_sum fun j _ => hx_ode j t ht
    have hsc := hsum_d.const_smul ((N : ℝ)⁻¹)
    convert hsc using 1
    have hcancel : ∑ j : Fin N, ∑ k : Fin N, adjMat G j k • (x j t - x k t) = 0 := by
      have h1 : (∑ j : Fin N, ∑ k : Fin N, adjMat G j k • (x j t - x k t)) =
          -(∑ j : Fin N, ∑ k : Fin N, adjMat G j k • (x j t - x k t)) := by
        conv_rhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [adjMat_symm G k j, ← smul_neg, neg_sub]
      ext a
      have ha := congrFun h1 a
      simp only [Pi.neg_apply, Pi.zero_apply] at ha ⊢
      linarith
    have hmul_sum_B : ∀ (S : Finset (Fin N)) (f : Fin N → Fin n → ℝ),
        ∑ j ∈ S, B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec (f j)) =
          B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec (∑ j ∈ S, f j)) := by
      intro S f; induction S using Finset.induction with
      | empty => simp [Matrix.mulVec_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Matrix.mulVec_add, Matrix.mulVec_add]
    have hmul_sum_A : ∀ (S : Finset (Fin N)) (f : Fin N → Fin n → ℝ),
        ∑ j ∈ S, A.mulVec (f j) = A.mulVec (∑ j ∈ S, f j) := by
      intro S f; induction S using Finset.induction with
      | empty => simp [Matrix.mulVec_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Matrix.mulVec_add]
    rw [Finset.sum_add_distrib, hmul_sum_A, hmul_sum_B, hcancel, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_smul]
  have he_ode : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
      HasDerivAt (e i)
        (A.mulVec (e i t) +
          B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec (∑ j : Fin N, adjMat G i j • (e i t - e j t)))) t := by
    intro i t ht
    have hsub := (hx_ode i t ht).sub (hxbar_ode t ht)
    convert hsub using 1
    simp_rw [he_diff]
    rw [Matrix.mulVec_sub]; abel
  -- Lyapunov function V(t) = ∑_i e_i(t)^T P⁻¹ e_i(t)
  let V : ℝ → ℝ := fun t => ∑ i : Fin N, dotProduct (e i t) (P⁻¹.mulVec (e i t))
  rcases linear_lmi_quad_bound G hG A B P hP hLMI c hc_eig with ⟨δ, hδ_pos, hδ⟩
  rcases matrix_quadForm_upper_bound P⁻¹ with ⟨CP, hCP_pos, hCP⟩
  rcases posDef_exists_lower_bound P⁻¹ hP.inv with ⟨cP, hcP_pos, hcP⟩
  have hV_deriv : ∀ t : ℝ, 0 ≤ t → ∃ v', HasDerivAt V v' t ∧ v' ≤ -(δ / CP) * V t := by
    intro t ht
    have hd_each : ∀ i : Fin N,
        HasDerivAt (fun s => dotProduct (e i s) (P⁻¹.mulVec (e i s)))
          (2 * dotProduct (e i t) (P⁻¹.mulVec (A.mulVec (e i t) +
            B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec (∑ j : Fin N, adjMat G i j • (e i t - e j t)))))) t :=
      fun i => hasDerivAt_quadForm P⁻¹ hPinvT (he_ode i t ht)
    refine ⟨_, HasDerivAt.fun_sum fun i _ => hd_each i, ?_⟩
    have halg : (∑ i : Fin N, 2 * dotProduct (e i t) (P⁻¹.mulVec (A.mulVec (e i t) +
          B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec (∑ j : Fin N, adjMat G i j • (e i t - e j t)))))) =
        2 * (∑ i : Fin N, dotProduct (e i t) ((P⁻¹ * A).mulVec (e i t))) -
        2 * c * (∑ i : Fin N, ∑ j : Fin N,
          lapMat G i j * dotProduct (e i t) ((P⁻¹ * B * B.transpose * P⁻¹).mulVec (e j t))) := by
      rw [← adj_diff_eq_lap_sum G (P⁻¹ * B * B.transpose * P⁻¹) (fun i => e i t)]
      have hterm : ∀ i : Fin N,
          2 * dotProduct (e i t) (P⁻¹.mulVec (A.mulVec (e i t) +
            B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec (∑ j : Fin N, adjMat G i j • (e i t - e j t))))) =
          2 * dotProduct (e i t) ((P⁻¹ * A).mulVec (e i t)) -
          2 * c * ∑ j : Fin N, adjMat G i j *
            dotProduct (e i t) ((P⁻¹ * B * B.transpose * P⁻¹).mulVec (e i t - e j t)) := by
        intro i
        rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]
        have hlin : P⁻¹.mulVec (B.mulVec ((c • (-(B.transpose * P⁻¹))).mulVec
            (∑ j : Fin N, adjMat G i j • (e i t - e j t)))) =
            -(c • ∑ j : Fin N, adjMat G i j • (P⁻¹ * B * B.transpose * P⁻¹).mulVec (e i t - e j t)) := by
          have hmat : P⁻¹ * B * (c • (-(B.transpose * P⁻¹))) = -(c • (P⁻¹ * B * B.transpose * P⁻¹)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
              smul_neg, Matrix.mul_assoc]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat,
            Matrix.neg_mulVec, Matrix.smul_mulVec]
          congr 2
          have hms : ∀ (S : Finset (Fin N)),
              (P⁻¹ * B * B.transpose * P⁻¹).mulVec (∑ j ∈ S, adjMat G i j • (e i t - e j t)) =
                ∑ j ∈ S, adjMat G i j • (P⁻¹ * B * B.transpose * P⁻¹).mulVec (e i t - e j t) := by
            intro S; induction S using Finset.induction with
            | empty => simp [Matrix.mulVec_zero]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add,
                Matrix.mulVec_smul, ih]
          exact hms Finset.univ
        rw [hlin, dotProduct_neg, dotProduct_smul, smul_eq_mul]
        have hdot : dotProduct (e i t) (∑ j : Fin N, adjMat G i j • (P⁻¹ * B * B.transpose * P⁻¹).mulVec (e i t - e j t)) =
            ∑ j : Fin N, adjMat G i j * dotProduct (e i t) ((P⁻¹ * B * B.transpose * P⁻¹).mulVec (e i t - e j t)) := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
        rw [hdot]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [halg]
    have hbd := hδ (fun i => e i t) (he_sum t)
    have hV_le : V t ≤ CP * ∑ i : Fin N, dotProduct (e i t) (e i t) := by
      dsimp only [V]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hCP (e i t)
    have hdiv : (δ / CP) * V t ≤ δ * ∑ i : Fin N, dotProduct (e i t) (e i t) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hCP_pos]
      nlinarith
    linarith
  -- Exponential decay: d/dt (exp((δ/CP) t) * V t) ≤ 0
  let r : ℝ := δ / CP
  have hr_pos : 0 < r := div_pos hδ_pos hCP_pos
  have hexp_anti : ∀ t : ℝ, 0 ≤ t → Real.exp (r * t) * V t ≤ V 0 := by
    intro t ht
    have hd : ∀ s : ℝ, 0 ≤ s → ∃ w', HasDerivAt (fun u => Real.exp (r * u) * V u) w' s ∧ w' ≤ 0 := by
      intro s hs
      rcases hV_deriv s hs with ⟨v', hdv, hvle⟩
      have hexp : HasDerivAt (fun u => Real.exp (r * u)) (Real.exp (r * s) * r) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul r).exp
      refine ⟨Real.exp (r * s) * r * V s + Real.exp (r * s) * v', hexp.mul hdv, ?_⟩
      have hpos := Real.exp_pos (r * s)
      dsimp only [r] at hvle ⊢
      nlinarith
    have h := antitone_Ici_of_hasDerivAt_nonpos hd le_rfl ht
    simpa using h
  have hV_tendsto : Filter.Tendsto V Filter.atTop (nhds 0) := by
    have hV_nn : ∀ t : ℝ, 0 ≤ V t := fun t =>
      Finset.sum_nonneg fun i _ => posDef_quadForm_nonneg P⁻¹ hP.inv (e i t)
    have hupper : Filter.Tendsto (fun t => V 0 * Real.exp (-(r * t))) Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun t => -(r * t)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hr_pos Filter.tendsto_id)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (V 0)
    refine squeeze_zero' (Filter.Eventually.of_forall hV_nn) ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := hexp_anti t ht
    have h2 : Real.exp (-(r * t)) * (Real.exp (r * t) * V t) ≤ Real.exp (-(r * t)) * V 0 :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_comm] at h2
    exact h2
  have hsum_sq_tendsto : Filter.Tendsto (fun t => ∑ i : Fin N, dotProduct (e i t) (e i t))
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun t => (1 / cP) * V t) Filter.atTop (nhds 0) := by
      simpa using hV_tendsto.const_mul (1 / cP)
    refine squeeze_zero (fun t => Finset.sum_nonneg fun i _ => dotProduct_self_nonneg (e i t))
      (fun t => ?_) hupper
    have h1 : cP * ∑ i : Fin N, dotProduct (e i t) (e i t) ≤ V t := by
      dsimp only [V]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hcP (e i t)
    rw [one_div_mul_eq_div, le_div_iff₀ hcP_pos]
    linarith
  intro i j
  have h := tendsto_euclidNorm_diff_of_sum_sq hsum_sq_tendsto i j
  simpa only [← he_diff] using h

-- Proof of claim_2 (Theorem 1: adaptive consensus protocol for linear multi-agent systems)
theorem prove_claim_2 : claim_2 := by
  intro N n p G _ hG A B P hP hLMI κ hκ_pos hκ_sym x c hc0 hx_ode hc_ode
  haveI : Nonempty (Fin N) := hG.nonempty
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hG.nonempty |>.trans_eq (Fintype.card_fin N))
  have hPinvT : (P⁻¹).transpose = P⁻¹ := (isHermitian_real_iff P⁻¹).mp hP.inv.1
  let Γ : Matrix (Fin n) (Fin n) ℝ := P⁻¹ * B * B.transpose * P⁻¹
  have hΓT : Γ.transpose = Γ := by
    dsimp only [Γ]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPinvT, Matrix.mul_assoc]
  -- Symmetry of c_{ij}(t) = c_{ji}(t) for all t ≥ 0
  have hc_sym : ∀ (i j : Fin N) (t : ℝ), 0 ≤ t → c i j t = c j i t := by
    intro i j t ht
    have h0 : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun u => c i j u - c j i u) 0 s := by
      intro s hs
      have hsub := (hc_ode i j s hs).sub (hc_ode j i s hs)
      convert hsub using 1
      have hneg : x j s - x i s = -(x i s - x j s) := by abel
      rw [hκ_sym j i, adjMat_symm G j i, hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_self]
    have hconst := const_of_hasDerivAt_zero h0 ht
    linarith [hc0 i j]
  -- Consensus error e_i(t) = x_i(t) - x̄(t)
  let xbar : ℝ → Fin n → ℝ := fun t => ((N : ℝ)⁻¹) • ∑ j : Fin N, x j t
  let e : Fin N → ℝ → Fin n → ℝ := fun i t => x i t - xbar t
  have he_sum : ∀ t : ℝ, ∑ i : Fin N, e i t = 0 := by
    intro t
    dsimp only [e, xbar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (ne_of_gt hN_pos), one_smul, sub_self]
  have he_diff : ∀ (i j : Fin N) (t : ℝ), x i t - x j t = e i t - e j t := fun i j t => by
    dsimp only [e]; abel
  -- Derivative of xbar: coupling cancels by symmetry of c_{ij} a_{ij}
  have hxbar_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt xbar (A.mulVec (xbar t)) t := by
    intro t ht
    have hsum_d : HasDerivAt (fun s => ∑ j : Fin N, x j s)
        (∑ j : Fin N, (A.mulVec (x j t) +
          B.mulVec ((-(B.transpose * P⁻¹)).mulVec (∑ k : Fin N, (c j k t * adjMat G j k) • (x j t - x k t))))) t :=
      HasDerivAt.fun_sum fun j _ => hx_ode j t ht
    have hsc := hsum_d.const_smul ((N : ℝ)⁻¹)
    convert hsc using 1
    have hcancel : ∑ j : Fin N, ∑ k : Fin N, (c j k t * adjMat G j k) • (x j t - x k t) = 0 := by
      have h1 : (∑ j : Fin N, ∑ k : Fin N, (c j k t * adjMat G j k) • (x j t - x k t)) =
          -(∑ j : Fin N, ∑ k : Fin N, (c j k t * adjMat G j k) • (x j t - x k t)) := by
        conv_rhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hc_sym k j t ht, adjMat_symm G k j, ← smul_neg, neg_sub]
      ext a
      have ha := congrFun h1 a
      simp only [Pi.neg_apply, Pi.zero_apply] at ha ⊢
      linarith
    have hmul_sum_B : ∀ (S : Finset (Fin N)) (f : Fin N → Fin n → ℝ),
        ∑ j ∈ S, B.mulVec ((-(B.transpose * P⁻¹)).mulVec (f j)) =
          B.mulVec ((-(B.transpose * P⁻¹)).mulVec (∑ j ∈ S, f j)) := by
      intro S f; induction S using Finset.induction with
      | empty => simp [Matrix.mulVec_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Matrix.mulVec_add, Matrix.mulVec_add]
    have hmul_sum_A : ∀ (S : Finset (Fin N)) (f : Fin N → Fin n → ℝ),
        ∑ j ∈ S, A.mulVec (f j) = A.mulVec (∑ j ∈ S, f j) := by
      intro S f; induction S using Finset.induction with
      | empty => simp [Matrix.mulVec_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Matrix.mulVec_add]
    rw [Finset.sum_add_distrib, hmul_sum_A, hmul_sum_B, hcancel, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_smul]
  have he_ode : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
      HasDerivAt (e i)
        (A.mulVec (e i t) +
          B.mulVec ((-(B.transpose * P⁻¹)).mulVec (∑ j : Fin N, (c i j t * adjMat G i j) • (e i t - e j t)))) t := by
    intro i t ht
    have hsub := (hx_ode i t ht).sub (hxbar_ode t ht)
    convert hsub using 1
    simp_rw [he_diff]
    rw [Matrix.mulVec_sub]; abel
  -- Pick α > 0 with α * λ_k ≥ 1 for all nonzero Laplacian eigenvalues
  rcases lapMat_pos_eig_exists_min G with ⟨α, hα_pos, hα⟩
  rcases linear_lmi_quad_bound G hG A B P hP hLMI α hα with ⟨δ, hδ_pos, hδ⟩
  -- Lyapunov function V₁(t) = ∑_i e_i^T P⁻¹ e_i + ∑_{i,j} (c_{ij} - α)^2 / (2 κ_{ij})
  let V₁ : ℝ → ℝ := fun t =>
    (∑ i : Fin N, dotProduct (e i t) (P⁻¹.mulVec (e i t))) +
    ∑ i : Fin N, ∑ j : Fin N, (c i j t - α) ^ 2 / (2 * κ i j)
  let g : ℝ → ℝ := fun t => ∑ i : Fin N, dotProduct (e i t) (e i t)
  have hV₁_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ V₁ t := fun t _ =>
    add_nonneg (Finset.sum_nonneg fun i _ => posDef_quadForm_nonneg P⁻¹ hP.inv (e i t))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        div_nonneg (sq_nonneg _) (by linarith [hκ_pos i j]))
  have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t _ =>
    Finset.sum_nonneg fun i _ => dotProduct_self_nonneg (e i t)
  have hV₁_deriv : ∀ t : ℝ, 0 ≤ t → ∃ v', HasDerivAt V₁ v' t ∧ v' ≤ -δ * g t := by
    intro t ht
    have hd1 : HasDerivAt (fun s => ∑ i : Fin N, dotProduct (e i s) (P⁻¹.mulVec (e i s)))
        (∑ i : Fin N, 2 * dotProduct (e i t) (P⁻¹.mulVec (A.mulVec (e i t) +
          B.mulVec ((-(B.transpose * P⁻¹)).mulVec (∑ j : Fin N, (c i j t * adjMat G i j) • (e i t - e j t)))))) t :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_quadForm P⁻¹ hPinvT (he_ode i t ht)
    have hd2 : HasDerivAt (fun s => ∑ i : Fin N, ∑ j : Fin N, (c i j s - α) ^ 2 / (2 * κ i j))
        (∑ i : Fin N, ∑ j : Fin N, ((c i j t - α) / κ i j *
          (κ i j * adjMat G i j * dotProduct (x i t - x j t) (Γ.mulVec (x i t - x j t))))) t :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        hasDerivAt_sq_shifted (hc_ode i j t ht)
    refine ⟨_, hd1.add hd2, ?_⟩
    -- Simplify first derivative sum
    have h1 : (∑ i : Fin N, 2 * dotProduct (e i t) (P⁻¹.mulVec (A.mulVec (e i t) +
          B.mulVec ((-(B.transpose * P⁻¹)).mulVec (∑ j : Fin N, (c i j t * adjMat G i j) • (e i t - e j t)))))) =
        2 * (∑ i : Fin N, dotProduct (e i t) ((P⁻¹ * A).mulVec (e i t))) -
        2 * ∑ i : Fin N, ∑ j : Fin N,
          (c i j t * adjMat G i j) * dotProduct (e i t) (Γ.mulVec (e i t - e j t)) := by
      have hterm : ∀ i : Fin N,
          2 * dotProduct (e i t) (P⁻¹.mulVec (A.mulVec (e i t) +
            B.mulVec ((-(B.transpose * P⁻¹)).mulVec (∑ j : Fin N, (c i j t * adjMat G i j) • (e i t - e j t))))) =
          2 * dotProduct (e i t) ((P⁻¹ * A).mulVec (e i t)) -
          2 * ∑ j : Fin N, (c i j t * adjMat G i j) * dotProduct (e i t) (Γ.mulVec (e i t - e j t)) := by
        intro i
        rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]
        have hlin : P⁻¹.mulVec (B.mulVec ((-(B.transpose * P⁻¹)).mulVec
            (∑ j : Fin N, (c i j t * adjMat G i j) • (e i t - e j t)))) =
            -(∑ j : Fin N, (c i j t * adjMat G i j) • Γ.mulVec (e i t - e j t)) := by
          have hmat : P⁻¹ * B * (-(B.transpose * P⁻¹)) = -Γ := by
            dsimp only [Γ]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat, Matrix.neg_mulVec]
          congr 1
          have hms : ∀ (S : Finset (Fin N)),
              Γ.mulVec (∑ j ∈ S, (c i j t * adjMat G i j) • (e i t - e j t)) =
                ∑ j ∈ S, (c i j t * adjMat G i j) • Γ.mulVec (e i t - e j t) := by
            intro S; induction S using Finset.induction with
            | empty => simp [Matrix.mulVec_zero]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add,
                Matrix.mulVec_smul, ih]
          exact hms Finset.univ
        rw [hlin, dotProduct_neg]
        have hdot : dotProduct (e i t) (∑ j : Fin N, (c i j t * adjMat G i j) • Γ.mulVec (e i t - e j t)) =
            ∑ j : Fin N, (c i j t * adjMat G i j) * dotProduct (e i t) (Γ.mulVec (e i t - e j t)) := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
        rw [hdot]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    -- Simplify second derivative sum using symm_edge_quad_eq
    have h2 : (∑ i : Fin N, ∑ j : Fin N, ((c i j t - α) / κ i j *
          (κ i j * adjMat G i j * dotProduct (x i t - x j t) (Γ.mulVec (x i t - x j t))))) =
        2 * (∑ i : Fin N, ∑ j : Fin N, (c i j t * adjMat G i j) * dotProduct (e i t) (Γ.mulVec (e i t - e j t))) -
        2 * α * (∑ i : Fin N, ∑ j : Fin N, lapMat G i j * dotProduct (e i t) (Γ.mulVec (e j t))) := by
      have hsimp : (∑ i : Fin N, ∑ j : Fin N, ((c i j t - α) / κ i j *
            (κ i j * adjMat G i j * dotProduct (x i t - x j t) (Γ.mulVec (x i t - x j t))))) =
          ∑ i : Fin N, ∑ j : Fin N,
            ((c i j t - α) * adjMat G i j) * dotProduct (e i t - e j t) (Γ.mulVec (e i t - e j t)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [he_diff i j t]
        have hκne : κ i j ≠ 0 := ne_of_gt (hκ_pos i j)
        field_simp [hκne]
      rw [hsimp]
      rw [symm_edge_quad_eq (fun i j => (c i j t - α) * adjMat G i j)
        (fun i j => by rw [hc_sym i j t ht, adjMat_symm G i j])
        (fun i => by rw [adjMat_diag, mul_zero]) Γ hΓT (fun i => e i t)]
      rw [← adj_diff_eq_lap_sum G Γ (fun i => e i t)]
      have hsplit : (∑ i : Fin N, ∑ j : Fin N,
            ((c i j t - α) * adjMat G i j) * dotProduct (e i t) (Γ.mulVec (e i t - e j t))) =
          (∑ i : Fin N, ∑ j : Fin N, (c i j t * adjMat G i j) * dotProduct (e i t) (Γ.mulVec (e i t - e j t))) -
          α * (∑ i : Fin N, ∑ j : Fin N, adjMat G i j * dotProduct (e i t) (Γ.mulVec (e i t - e j t))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]; ring
    rw [h1, h2]
    have hbd := hδ (fun i => e i t) (he_sum t)
    dsimp only [g, Γ] at hbd ⊢
    linarith
  -- V₁(t) ≤ V₁(0) for all t ≥ 0
  have hV₁_le : ∀ t : ℝ, 0 ≤ t → V₁ t ≤ V₁ 0 := fun t ht =>
    antitone_Ici_of_hasDerivAt_nonpos (fun s hs => by
      rcases hV₁_deriv s hs with ⟨v', hd, hle⟩
      exact ⟨v', hd, le_trans hle (by nlinarith [hg_nn s hs])⟩) le_rfl ht
  -- Uniform bounds on e_i(t) and c_{ij}(t) from V₁(t) ≤ V₁(0)
  rcases posDef_exists_lower_bound P⁻¹ hP.inv with ⟨cP, hcP_pos, hcP⟩
  have he_bdd : ∀ (t : ℝ) (i : Fin N) (a : Fin n), 0 ≤ t → |e i t a| ≤ Real.sqrt (V₁ 0 / cP) + 1 := by
    intro t i a ht
    have h1 : (e i t a) ^ 2 ≤ dotProduct (e i t) (e i t) := by
      rw [dotProduct_self_eq_sum_sq]
      exact Finset.single_le_sum (fun m _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 : cP * dotProduct (e i t) (e i t) ≤ V₁ t := by
      have hterm : dotProduct (e i t) (P⁻¹.mulVec (e i t)) ≤
          ∑ j : Fin N, dotProduct (e j t) (P⁻¹.mulVec (e j t)) :=
        Finset.single_le_sum (fun j _ => posDef_quadForm_nonneg P⁻¹ hP.inv (e j t)) (Finset.mem_univ i)
      have hnn2 : 0 ≤ ∑ r : Fin N, ∑ s : Fin N, (c r s t - α) ^ 2 / (2 * κ r s) :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
          div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hκ_pos r s)))
      have := hcP (e i t)
      dsimp only [V₁]; linarith
    have hsq : (e i t a) ^ 2 ≤ V₁ 0 / cP := by
      rw [le_div_iff₀ hcP_pos]
      have := hV₁_le t ht
      nlinarith
    have habs : |e i t a| ≤ Real.sqrt (V₁ 0 / cP) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    linarith
  have hc_bdd_term : ∀ (i j : Fin N) (t : ℝ), 0 ≤ t →
      |c i j t| ≤ |α| + Real.sqrt (2 * κ i j * V₁ 0) + 1 := by
    intro i j t ht
    have h1 : (c i j t - α) ^ 2 / (2 * κ i j) ≤ V₁ t := by
      have hnn1 : 0 ≤ ∑ r : Fin N, dotProduct (e r t) (P⁻¹.mulVec (e r t)) :=
        Finset.sum_nonneg fun r _ => posDef_quadForm_nonneg P⁻¹ hP.inv (e r t)
      have hterm1 : (c i j t - α) ^ 2 / (2 * κ i j) ≤
          ∑ s : Fin N, (c i s t - α) ^ 2 / (2 * κ i s) :=
        Finset.single_le_sum (f := fun s => (c i s t - α) ^ 2 / (2 * κ i s))
          (fun s _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hκ_pos i s)))) (Finset.mem_univ j)
      have hterm2 : (∑ s : Fin N, (c i s t - α) ^ 2 / (2 * κ i s)) ≤
          ∑ r : Fin N, ∑ s : Fin N, (c r s t - α) ^ 2 / (2 * κ r s) :=
        Finset.single_le_sum (f := fun r => ∑ s : Fin N, (c r s t - α) ^ 2 / (2 * κ r s))
          (fun r _ => Finset.sum_nonneg fun s _ =>
            div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hκ_pos r s)))) (Finset.mem_univ i)
      dsimp only [V₁]; linarith
    have hsq : (c i j t - α) ^ 2 ≤ 2 * κ i j * V₁ 0 := by
      have hκ2 : 0 < 2 * κ i j := by linarith [hκ_pos i j]
      have := (div_le_iff₀ hκ2).mp (le_trans h1 (hV₁_le t ht))
      linarith
    have habs : |c i j t - α| ≤ Real.sqrt (2 * κ i j * V₁ 0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    have htri : |c i j t| ≤ |c i j t - α| + |α| := by
      calc |c i j t| = |(c i j t - α) + α| := by ring_nf
        _ ≤ |c i j t - α| + |α| := abs_add_le _ _
    linarith
  -- Uniform bound on |g'(t)| so MVT Barbalat applies
  let Re : ℝ := Real.sqrt (V₁ 0 / cP) + 1
  have hRe_nn : 0 ≤ Re := by linarith [Real.sqrt_nonneg (V₁ 0 / cP)]
  let Rc : ℝ := ∑ i : Fin N, ∑ j : Fin N, (|α| + Real.sqrt (2 * κ i j * V₁ 0) + 1)
  have hRc_nn : 0 ≤ Rc := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => by
    linarith [abs_nonneg α, Real.sqrt_nonneg (2 * κ r s * V₁ 0)]
  have hc_ub : ∀ (i j : Fin N) (t : ℝ), 0 ≤ t → |c i j t| ≤ Rc := fun i j t ht => by
    have hnn : ∀ r s : Fin N, 0 ≤ |α| + Real.sqrt (2 * κ r s * V₁ 0) + 1 := fun r s => by
      linarith [abs_nonneg α, Real.sqrt_nonneg (2 * κ r s * V₁ 0)]
    have hle1 : |α| + Real.sqrt (2 * κ i j * V₁ 0) + 1 ≤
        ∑ s : Fin N, (|α| + Real.sqrt (2 * κ i s * V₁ 0) + 1) :=
      Finset.single_le_sum (fun s _ => hnn i s) (Finset.mem_univ j)
    have hle2 : (∑ s : Fin N, (|α| + Real.sqrt (2 * κ i s * V₁ 0) + 1)) ≤ Rc :=
      Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun s _ => hnn r s) (Finset.mem_univ i)
    linarith [hc_bdd_term i j t ht]
  let Kmat : Matrix (Fin n) (Fin n) ℝ := B * (-(B.transpose * P⁻¹))
  let MA : ℝ := ∑ a : Fin n, ∑ b : Fin n, |A a b|
  let MK : ℝ := ∑ a : Fin n, ∑ b : Fin n, |Kmat a b|
  let Bde : ℝ := MA * Re + MK * ((N : ℝ) * Rc * (2 * Re))
  let M : ℝ := 1 + 2 * (N : ℝ) * (n : ℝ) * Re * Bde
  have hM_pos : 0 < M := by
    have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    have hMK_nn : 0 ≤ MK := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    have hBde_nn : 0 ≤ Bde := by dsimp only [Bde]; positivity
    have hprod_nn : 0 ≤ 2 * (N : ℝ) * (n : ℝ) * Re * Bde := by positivity
    dsimp only [M]; linarith
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → ∃ g', HasDerivAt g g' t ∧ -M ≤ g' := by
    intro t ht
    let uvec : Fin N → Fin n → ℝ := fun i =>
      ∑ j : Fin N, (c i j t * adjMat G i j) • (e i t - e j t)
    let de : Fin N → Fin n → ℝ := fun i => A.mulVec (e i t) + Kmat.mulVec (uvec i)
    have hde : ∀ i : Fin N, HasDerivAt (e i) (de i) t := fun i => by
      have h := he_ode i t ht
      simpa only [de, uvec, Kmat, Matrix.mulVec_mulVec] using h
    refine ⟨∑ i : Fin N, 2 * dotProduct (e i t) (de i),
      HasDerivAt.fun_sum fun i _ => hasDerivAt_dotProduct_self (hde i), ?_⟩
    have huvec_bd : ∀ (i : Fin N) (b : Fin n), |uvec i b| ≤ (N : ℝ) * Rc * (2 * Re) := by
      intro i b
      dsimp only [uvec]
      rw [Finset.sum_apply]
      calc |∑ j : Fin N, ((c i j t * adjMat G i j) • (e i t - e j t)) b|
          ≤ ∑ j : Fin N, |((c i j t * adjMat G i j) • (e i t - e j t)) b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, Rc * (2 * Re) := Finset.sum_le_sum fun j _ => by
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul]
            have hadj : |adjMat G i j| ≤ 1 := by
              simp only [adjMat, Matrix.of_apply]; split_ifs <;> norm_num
            have hdiff : |e i t b - e j t b| ≤ 2 * Re := by
              calc |e i t b - e j t b| ≤ |e i t b| + |e j t b| := abs_sub _ _
                _ ≤ Re + Re := add_le_add (he_bdd t i b ht) (he_bdd t j b ht)
                _ = 2 * Re := by ring
            have hca : |c i j t| * |adjMat G i j| ≤ Rc := by
              calc |c i j t| * |adjMat G i j| ≤ Rc * 1 :=
                    mul_le_mul (hc_ub i j t ht) hadj (abs_nonneg _) hRc_nn
                _ = Rc := mul_one _
            exact mul_le_mul hca hdiff (abs_nonneg _) hRc_nn
        _ = (N : ℝ) * Rc * (2 * Re) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hde_bd : ∀ (i : Fin N) (a : Fin n), |de i a| ≤ Bde := fun i a => by
      dsimp only [de, Bde]
      rw [Pi.add_apply]
      have h1 : |A.mulVec (e i t) a| ≤ MA * Re := abs_mulVec_le A (e i t) hRe_nn (fun b => he_bdd t i b ht) a
      have h2 : |Kmat.mulVec (uvec i) a| ≤ MK * ((N : ℝ) * Rc * (2 * Re)) :=
        abs_mulVec_le Kmat (uvec i) (by positivity) (huvec_bd i) a
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hsum_abs : |∑ i : Fin N, 2 * dotProduct (e i t) (de i)| ≤ M := by
      have h1 := abs_sum_two_dotProduct_le (fun i => e i t) de hRe_nn (fun i a => he_bdd t i a ht) hde_bd
      dsimp only [M]; linarith
    linarith [(abs_le.mp hsum_abs).1]
  -- Apply MVT Barbalat lemma!
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) :=
    barbalat_mvt hδ_pos hM_pos hV₁_nn hg_nn hV₁_deriv hg_deriv
  constructor
  · intro i j
    have h := tendsto_euclidNorm_diff_of_sum_sq hg_tendsto i j
    simpa only [← he_diff] using h
  · intro i j
    refine tendsto_of_monotone_bddAbove (fun a b ha hab => ?_)
      ⟨|α| + Real.sqrt (2 * κ i j * V₁ 0) + 1, fun t ht => (abs_le.mp (hc_bdd_term i j t ht)).2⟩
    exact monotone_Ici_of_hasDerivAt_nonneg (fun s hs => ⟨_, hc_ode i j s hs,
      mul_nonneg (mul_nonneg (le_of_lt (hκ_pos i j)) (adjMat_nonneg G i j))
        (dotProduct_mulVec_Gamma_nonneg P hP B (x i s - x j s))⟩) ha hab

-- Refutation of claim_3 (Theorem 2: genuine printed erratum in eq. (14) for non-scalar diagonal T)
theorem refute_claim_3 : ¬ claim_3 := by
  intro hclaim
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(-3 / 4 : ℝ), 0; 0, -100]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let D₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v => ![0, v 0]
  let γ : ℝ := 1
  have hγ : 0 < γ := zero_lt_one
  have hf_lip : ∀ u v : Fin 2 → ℝ, euclidNorm (f u - f v) ≤ γ * euclidNorm (u - v) := by
    intro u v
    dsimp only [euclidNorm, γ, f]
    rw [one_mul]
    refine Real.sqrt_le_sqrt ?_
    simp [Fin.sum_univ_two]
    nlinarith [sq_nonneg (u 1 - v 1)]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hQ : Q.PosDef := Matrix.PosDef.one
  let τ : ℝ := 1
  have hτ : 0 < τ := zero_lt_one
  let tDiag : Fin 2 → ℝ := ![1, (1 / 10 : ℝ)]
  have htDiag : ∀ k : Fin 2, 0 < tDiag k := fun k => by fin_cases k <;> norm_num [tDiag]
  have hLMI : (-(Matrix.fromBlocks
      (A * Q + Q * A.transpose - τ • (B * B.transpose) + (γ ^ 2) • (D₁ * Matrix.diagonal tDiag * D₁.transpose))
      Q Q (-(Matrix.diagonal tDiag)))).PosDef := by
    rw [posDef_iff_dotProduct]
    constructor
    · rw [isHermitian_real_iff, Matrix.transpose_neg, Matrix.fromBlocks_transpose]
      have hQ_sym : Q.transpose = Q := by dsimp only [Q]; exact Matrix.transpose_one
      have hT_sym : (Matrix.diagonal tDiag).transpose = Matrix.diagonal tDiag := Matrix.diagonal_transpose tDiag
      have h11 : (A * Q + Q * A.transpose - τ • (B * B.transpose) +
          (γ ^ 2) • (D₁ * Matrix.diagonal tDiag * D₁.transpose)).transpose =
          A * Q + Q * A.transpose - τ • (B * B.transpose) +
          (γ ^ 2) • (D₁ * Matrix.diagonal tDiag * D₁.transpose) := by
        simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hQ_sym, hT_sym, Matrix.mul_assoc]
        rw [add_comm (Q * A.transpose) (A * Q)]
      rw [h11, hQ_sym, Matrix.transpose_neg, hT_sym]
    · intro v hv
      let u0 := v (Sum.inl 0)
      let u1 := v (Sum.inl 1)
      let w0 := v (Sum.inr 0)
      let w1 := v (Sum.inr 1)
      have hne : u0 ≠ 0 ∨ u1 ≠ 0 ∨ w0 ≠ 0 ∨ w1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv
        ext i
        rcases i with i | i <;> fin_cases i
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2.1
        · exact hall.2.2.2
      have hquad : dotProduct v ((-(Matrix.fromBlocks
          (A * Q + Q * A.transpose - τ • (B * B.transpose) + (γ ^ 2) • (D₁ * Matrix.diagonal tDiag * D₁.transpose))
          Q Q (-(Matrix.diagonal tDiag)))).mulVec v) =
          (2 / 5 : ℝ) * u0 ^ 2 + (u0 - w0) ^ 2 + 191 * u1 ^ 2 + (1 / 10 : ℝ) * (10 * u1 - w1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, A, B, D₁, Q, τ, γ, tDiag,
          u0, u1, w0, w1, Fin.sum_univ_one]
        norm_num
        ring
      rw [hquad]
      rcases hne with h | h | h | h
      · have : 0 < u0 ^ 2 := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (u0 - w0), sq_nonneg u1, sq_nonneg (10 * u1 - w1)]
      · have : 0 < u1 ^ 2 := sq_pos_of_ne_zero h; nlinarith [sq_nonneg u0, sq_nonneg (u0 - w0), sq_nonneg (10 * u1 - w1)]
      · by_cases hu0 : u0 = 0
        · rw [hu0]; have : 0 < w0 ^ 2 := sq_pos_of_ne_zero h; nlinarith [sq_nonneg u1, sq_nonneg (10 * u1 - w1)]
        · have : 0 < u0 ^ 2 := sq_pos_of_ne_zero hu0; nlinarith [sq_nonneg (u0 - w0), sq_nonneg u1, sq_nonneg (10 * u1 - w1)]
      · by_cases hu1 : u1 = 0
        · rw [hu1]; have : 0 < w1 ^ 2 := sq_pos_of_ne_zero h; nlinarith [sq_nonneg u0, sq_nonneg (u0 - w0)]
        · have : 0 < u1 ^ 2 := sq_pos_of_ne_zero hu1; nlinarith [sq_nonneg u0, sq_nonneg (u0 - w0), sq_nonneg (10 * u1 - w1)]
  let κ : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
  let x : Fin 2 → ℝ → Fin 2 → ℝ := fun i t =>
    if i = 0 then ![Real.exp (t / 4), 0] else ![-Real.exp (t / 4), 0]
  let c : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ _ => 0
  have hQinv : Q⁻¹ = 1 := by
    calc Q⁻¹ = Q * Q⁻¹ := by dsimp only [Q]; rw [Matrix.one_mul]
      _ = 1 := matrix_mul_inv_self_of_posDef Q hQ
  have hx_ode : ∀ (i : Fin 2) (t : ℝ), 0 ≤ t →
      HasDerivAt (x i)
        (A.mulVec (x i t) + D₁.mulVec (f (x i t)) +
          B.mulVec ((-(B.transpose * Q⁻¹)).mulVec
            (∑ j : Fin 2, (c i j t * adjMat G i j) • (x i t - x j t)))) t := by
    intro i t _
    have hsum0 : (∑ j : Fin 2, (c i j t * adjMat G i j) • (x i t - x j t)) = 0 := by simp [c]
    rw [hsum0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have hexp : HasDerivAt (fun s => Real.exp (s / 4)) (Real.exp (t / 4) * (1 / 4)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := (hasDerivAt_id t).div_const 4
      simpa using h1.exp
    rw [hasDerivAt_pi]
    intro k
    fin_cases i <;> fin_cases k
    · change HasDerivAt (fun s => Real.exp (s / 4)) ((A.mulVec (x 0 t) + D₁.mulVec (f (x 0 t))) 0) t
      have hval : (A.mulVec (x 0 t) + D₁.mulVec (f (x 0 t))) 0 = Real.exp (t / 4) * (1 / 4) := by
        simp [x, A, D₁, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hval]; exact hexp
    · change HasDerivAt (fun _ => (0 : ℝ)) ((A.mulVec (x 0 t) + D₁.mulVec (f (x 0 t))) 1) t
      have hval : (A.mulVec (x 0 t) + D₁.mulVec (f (x 0 t))) 1 = 0 := by
        simp [x, A, D₁, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hval]; exact hasDerivAt_const t (0 : ℝ)
    · change HasDerivAt (fun s => -Real.exp (s / 4)) ((A.mulVec (x 1 t) + D₁.mulVec (f (x 1 t))) 0) t
      have hval : (A.mulVec (x 1 t) + D₁.mulVec (f (x 1 t))) 0 = -(Real.exp (t / 4) * (1 / 4)) := by
        simp [x, A, D₁, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hval]; exact hexp.neg
    · change HasDerivAt (fun _ => (0 : ℝ)) ((A.mulVec (x 1 t) + D₁.mulVec (f (x 1 t))) 1) t
      have hval : (A.mulVec (x 1 t) + D₁.mulVec (f (x 1 t))) 1 = 0 := by
        simp [x, A, D₁, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hval]; exact hasDerivAt_const t (0 : ℝ)
  have hc_ode : ∀ (i j : Fin 2) (t : ℝ), 0 ≤ t →
      HasDerivAt (c i j)
        (κ i j * adjMat G i j *
          dotProduct (x i t - x j t)
            ((Q⁻¹ * B * B.transpose * Q⁻¹).mulVec (x i t - x j t))) t := by
    intro i j t _
    have hzero : dotProduct (x i t - x j t) ((Q⁻¹ * B * B.transpose * Q⁻¹).mulVec (x i t - x j t)) = 0 := by
      rw [hQinv]
      fin_cases i <;> fin_cases j <;>
        simp [x, B, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hzero, mul_zero]
    exact hasDerivAt_const t (0 : ℝ)
  have hres := hclaim 2 2 1 G hG A B D₁ f γ hγ hf_lip Q τ tDiag hQ hτ htDiag hLMI
    κ (fun _ _ => zero_lt_one) (fun _ _ => rfl) x c (fun _ _ => rfl) hx_ode hc_ode
  have htend := hres.1 0 1
  rw [Metric.tendsto_atTop] at htend
  rcases htend 1 zero_lt_one with ⟨T, hT⟩
  let t0 : ℝ := max T 0
  have hdist := hT t0 (le_max_left T 0)
  have hnorm_ge : 2 ≤ euclidNorm (x 0 t0 - x 1 t0) := by
    dsimp only [euclidNorm, x]
    simp only [ite_true, Fin.one_eq_zero_iff, Nat.succ_ne_self, ite_false,
      Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, sub_neg_eq_add, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hexp_ge : 1 ≤ Real.exp (t0 / 4) := Real.one_le_exp (by linarith [le_max_right T 0])
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp (t0 / 4) + Real.exp (t0 / 4)) ^ 2 := by nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hnn : 0 ≤ euclidNorm (x 0 t0 - x 1 t0) := Real.sqrt_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
  linarith

-- Proof of claim_4 (Theorem 3: leader-follower adaptive consensus protocol)
theorem prove_claim_4 : claim_4 := by
  intro N n p G _ hG A B P hP hLMI d hd_nn hd_pos κ κ_l hκ_pos hκ_sym hκ_l_pos
    x₀ x c c_l hc0 hx₀_ode hx_ode hc_ode hc_l_ode
  have hPT : P.transpose = P := (isHermitian_real_iff P).mp hP.1
  have hPinvT : (P⁻¹).transpose = P⁻¹ := (isHermitian_real_iff P⁻¹).mp hP.inv.1
  have hPPinv : P * P⁻¹ = 1 := matrix_mul_inv_self_of_posDef P hP
  let Γ : Matrix (Fin n) (Fin n) ℝ := P⁻¹ * B * B.transpose * P⁻¹
  have hΓT : Γ.transpose = Γ := by
    dsimp only [Γ]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPinvT, Matrix.mul_assoc]
  -- Symmetry of c_{ij}(t) = c_{ji}(t) for all t ≥ 0
  have hc_sym : ∀ (i j : Fin N) (t : ℝ), 0 ≤ t → c i j t = c j i t := by
    intro i j t ht
    have h0 : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun u => c i j u - c j i u) 0 s := by
      intro s hs
      have hsub := (hc_ode i j s hs).sub (hc_ode j i s hs)
      convert hsub using 1
      have hneg : x j s - x i s = -(x i s - x j s) := by abel
      rw [hκ_sym j i, adjMat_symm G j i, hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_self]
    have hconst := const_of_hasDerivAt_zero h0 ht
    linarith [hc0 i j]
  -- Tracking errors ε_i(t) = x_i(t) - x₀(t)
  let err : Fin N → ℝ → Fin n → ℝ := fun i t => x i t - x₀ t
  have herr_diff : ∀ (i j : Fin N) (t : ℝ), x i t - x j t = err i t - err j t := fun i j t => by
    dsimp only [err]; abel
  have herr_ode : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
      HasDerivAt (err i)
        (A.mulVec (err i t) +
          B.mulVec ((-(B.transpose * P⁻¹)).mulVec
            ((∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) +
              (c_l i t * d i) • err i t))) t := by
    intro i t ht
    have hsub := (hx_ode i t ht).sub (hx₀_ode t ht)
    convert hsub using 1
    simp_rw [herr_diff]
    rw [Matrix.mulVec_sub]; abel
  -- Matrix M = L + diag(d) is symmetric positive definite
  let M_ld : Matrix (Fin N) (Fin N) ℝ := lapMat G + Matrix.diagonal d
  have hM_pd : M_ld.PosDef := lapMat_plus_diag_posDef G hG d hd_nn hd_pos
  have hM_H : M_ld.IsHermitian := hM_pd.1
  rcases posDef_exists_lower_bound M_ld hM_pd with ⟨μmin, hμmin_pos, hμmin⟩
  have hMeig_ge : ∀ k : Fin N, μmin ≤ hM_H.eigenvalues k := by
    intro k
    let u : Fin N → ℝ := (hM_H.eigenvectorBasis k).ofLp
    have hu_norm : dotProduct u u = 1 := eigenvectorBasis_dotProduct_self hM_H k
    have h := hμmin u
    rw [hM_H.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, mul_one] at h
    exact h
  let β : ℝ := 1 / μmin
  have hβ_pos : 0 < β := div_pos zero_lt_one hμmin_pos
  have hβ_eig : ∀ k : Fin N, 1 ≤ β * hM_H.eigenvalues k := fun k => by
    dsimp only [β]
    rw [one_div_mul_eq_div, le_div_iff₀ hμmin_pos, one_mul]
    exact hMeig_ge k
  -- LMI coercivity for (I_N ⊗ (AP + PA^T) - 2 β (L + diag d) ⊗ BB^T)
  rcases posDef_exists_lower_bound _ hLMI with ⟨cL, hcL_pos, hcL⟩
  rcases posDef_exists_lower_bound (P⁻¹ * P⁻¹) (by
    rw [posDef_iff_dotProduct]
    refine ⟨by rw [isHermitian_real_iff, Matrix.transpose_mul, hPinvT], fun v hv => ?_⟩
    have h : dotProduct v ((P⁻¹ * P⁻¹).mulVec v) = dotProduct (P⁻¹.mulVec v) (P⁻¹.mulVec v) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose P⁻¹, hPinvT]
    rw [h, dotProduct_self_eq_sum_sq]
    have hne : P⁻¹.mulVec v ≠ 0 := by
      intro h0; apply hv
      have := congrArg (P.mulVec) h0
      rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have hex : ∃ k : Fin n, P⁻¹.mulVec v k ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨k, hk⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hk)
      (Finset.single_le_sum (fun m _ => sq_nonneg _) (Finset.mem_univ k))) with ⟨cP2, hcP2_pos, hcP2⟩
  let δ : ℝ := cL * cP2
  have hδ_pos : 0 < δ := mul_pos hcL_pos hcP2_pos
  have hquad_bd : ∀ w : Fin N → Fin n → ℝ,
      2 * (∑ i : Fin N, dotProduct (w i) ((P⁻¹ * A).mulVec (w i))) -
      2 * β * (∑ i : Fin N, ∑ j : Fin N, M_ld i j * dotProduct (w i) (Γ.mulVec (w j))) ≤
      -δ * ∑ i : Fin N, dotProduct (w i) (w i) := by
    intro w
    let wt : Fin N → Fin n → ℝ := fun i => P⁻¹.mulVec (w i)
    have h1 : 2 * (∑ i : Fin N, dotProduct (w i) ((P⁻¹ * A).mulVec (w i))) =
        ∑ i : Fin N, dotProduct (wt i) ((A * P + P * A.transpose).mulVec (wt i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw_eq : w i = P.mulVec (wt i) := by
        dsimp only [wt]; rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
      have hA1 : dotProduct (w i) ((P⁻¹ * A).mulVec (w i)) = dotProduct (wt i) ((A * P).mulVec (wt i)) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose P⁻¹, hPinvT, dotProduct_comm]
        change dotProduct (wt i) (A.mulVec (w i)) = _
        rw [hw_eq, Matrix.mulVec_mulVec]
      have hA2 : dotProduct (wt i) ((P * A.transpose).mulVec (wt i)) = dotProduct (wt i) ((A * P).mulVec (wt i)) := by
        rw [dotProduct_mulVec_transpose (P * A.transpose), Matrix.transpose_mul, Matrix.transpose_transpose, hPT]
      rw [Matrix.add_mulVec, dotProduct_add, hA1, hA2]; ring
    have h2 : (∑ i : Fin N, ∑ j : Fin N, M_ld i j * dotProduct (w i) (Γ.mulVec (w j))) =
        ∑ i : Fin N, ∑ j : Fin N, M_ld i j * dotProduct (wt i) ((B * B.transpose).mulVec (wt j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      dsimp only [wt, Γ]
      rw [Matrix.mul_assoc P⁻¹ B B.transpose, Matrix.mul_assoc P⁻¹ (B * B.transpose) P⁻¹,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_transpose P⁻¹, hPinvT, dotProduct_comm]
    rw [h1, h2]
    let ξ : Fin N → Fin n → ℝ := fun k => ∑ i : Fin N, eigMat hM_H i k • wt i
    rw [spectral_sum_quadForm hM_H (A * P + P * A.transpose) wt,
        spectral_kron_quadForm hM_H (B * B.transpose) wt,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ k : Fin N,
        dotProduct (ξ k) ((A * P + P * A.transpose).mulVec (ξ k)) -
        2 * β * (hM_H.eigenvalues k * dotProduct (ξ k) ((B * B.transpose).mulVec (ξ k))) ≤
        -cL * dotProduct (ξ k) (ξ k) := by
      intro k
      have hβk := hβ_eig k
      have hBB := dotProduct_mulVec_BBt_nonneg B (ξ k)
      have hlmi_k := hcL (ξ k)
      have hlmi_exp : dotProduct (ξ k) ((-(A * P + P * A.transpose - (2 : ℝ) • (B * B.transpose))).mulVec (ξ k)) =
          -(dotProduct (ξ k) ((A * P + P * A.transpose).mulVec (ξ k)) -
            2 * dotProduct (ξ k) ((B * B.transpose).mulVec (ξ k))) := by
        simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.sub_mulVec, dotProduct_sub,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hlmi_exp] at hlmi_k
      nlinarith
    have hξ_norm : ∑ k : Fin N, dotProduct (ξ k) (ξ k) = ∑ i : Fin N, dotProduct (wt i) (wt i) := by
      have h := spectral_sum_quadForm hM_H (1 : Matrix (Fin n) (Fin n) ℝ) wt
      simpa only [Matrix.one_mulVec] using h.symm
    have hwt_norm : cP2 * (∑ i : Fin N, dotProduct (w i) (w i)) ≤ ∑ i : Fin N, dotProduct (wt i) (wt i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hcP2 (w i)
      have heq : dotProduct (w i) ((P⁻¹ * P⁻¹).mulVec (w i)) = dotProduct (wt i) (wt i) := by
        dsimp only [wt]
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose P⁻¹, hPinvT]
      rwa [heq] at h
    calc (∑ k : Fin N,
          (dotProduct (ξ k) ((A * P + P * A.transpose).mulVec (ξ k)) -
            2 * β * (hM_H.eigenvalues k * dotProduct (ξ k) ((B * B.transpose).mulVec (ξ k)))))
        ≤ ∑ k : Fin N, (-cL) * dotProduct (ξ k) (ξ k) := Finset.sum_le_sum fun k _ => hterm_le k
      _ = -cL * ∑ k : Fin N, dotProduct (ξ k) (ξ k) := by rw [← Finset.mul_sum]
      _ = -cL * ∑ i : Fin N, dotProduct (wt i) (wt i) := by rw [hξ_norm]
      _ ≤ -cL * (cP2 * ∑ i : Fin N, dotProduct (w i) (w i)) := by nlinarith
      _ = -δ * ∑ i : Fin N, dotProduct (w i) (w i) := by dsimp only [δ]; ring
  -- Lyapunov function V₃(t) = ∑_i ε_i^T P⁻¹ ε_i + ∑_{i,j} (c_{ij} - β)^2 / (2 κ_{ij}) + ∑_i (c_i - β)^2 / κ_i
  let V₃ : ℝ → ℝ := fun t =>
    (∑ i : Fin N, dotProduct (err i t) (P⁻¹.mulVec (err i t))) +
    (∑ i : Fin N, ∑ j : Fin N, (c i j t - β) ^ 2 / (2 * κ i j)) +
    (∑ i : Fin N, (c_l i t - β) ^ 2 / κ_l i)
  let g : ℝ → ℝ := fun t => ∑ i : Fin N, dotProduct (err i t) (err i t)
  have hV₃_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ V₃ t := fun t _ =>
    add_nonneg (add_nonneg
      (Finset.sum_nonneg fun i _ => posDef_quadForm_nonneg P⁻¹ hP.inv (err i t))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        div_nonneg (sq_nonneg _) (by linarith [hκ_pos i j])))
      (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hκ_l_pos i)))
  have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t _ =>
    Finset.sum_nonneg fun i _ => dotProduct_self_nonneg (err i t)
  have hV₃_deriv : ∀ t : ℝ, 0 ≤ t → ∃ v', HasDerivAt V₃ v' t ∧ v' ≤ -δ * g t := by
    intro t ht
    have hd1 : HasDerivAt (fun s => ∑ i : Fin N, dotProduct (err i s) (P⁻¹.mulVec (err i s)))
        (∑ i : Fin N, 2 * dotProduct (err i t) (P⁻¹.mulVec (A.mulVec (err i t) +
          B.mulVec ((-(B.transpose * P⁻¹)).mulVec
            ((∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) +
              (c_l i t * d i) • err i t))))) t :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_quadForm P⁻¹ hPinvT (herr_ode i t ht)
    have hd2 : HasDerivAt (fun s => ∑ i : Fin N, ∑ j : Fin N, (c i j s - β) ^ 2 / (2 * κ i j))
        (∑ i : Fin N, ∑ j : Fin N, ((c i j t - β) / κ i j *
          (κ i j * adjMat G i j * dotProduct (x i t - x j t) (Γ.mulVec (x i t - x j t))))) t :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        hasDerivAt_sq_shifted (hc_ode i j t ht)
    have hd3 : HasDerivAt (fun s => ∑ i : Fin N, (c_l i s - β) ^ 2 / κ_l i)
        (∑ i : Fin N, (2 * (c_l i t - β) / κ_l i *
          (κ_l i * d i * dotProduct (x i t - x₀ t) (Γ.mulVec (x i t - x₀ t))))) t :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_sq_shifted_no_half (hc_l_ode i t ht)
    refine ⟨_, (hd1.add hd2).add hd3, ?_⟩
    have h1 : (∑ i : Fin N, 2 * dotProduct (err i t) (P⁻¹.mulVec (A.mulVec (err i t) +
          B.mulVec ((-(B.transpose * P⁻¹)).mulVec
            ((∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) +
              (c_l i t * d i) • err i t))))) =
        2 * (∑ i : Fin N, dotProduct (err i t) ((P⁻¹ * A).mulVec (err i t))) -
        2 * (∑ i : Fin N, ∑ j : Fin N,
          (c i j t * adjMat G i j) * dotProduct (err i t) (Γ.mulVec (err i t - err j t))) -
        2 * (∑ i : Fin N, (c_l i t * d i) * dotProduct (err i t) (Γ.mulVec (err i t))) := by
      have hterm : ∀ i : Fin N,
          2 * dotProduct (err i t) (P⁻¹.mulVec (A.mulVec (err i t) +
            B.mulVec ((-(B.transpose * P⁻¹)).mulVec
              ((∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) +
                (c_l i t * d i) • err i t)))) =
          2 * dotProduct (err i t) ((P⁻¹ * A).mulVec (err i t)) -
          2 * (∑ j : Fin N, (c i j t * adjMat G i j) * dotProduct (err i t) (Γ.mulVec (err i t - err j t))) -
          2 * ((c_l i t * d i) * dotProduct (err i t) (Γ.mulVec (err i t))) := by
        intro i
        rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]
        have hlin : P⁻¹.mulVec (B.mulVec ((-(B.transpose * P⁻¹)).mulVec
            ((∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) +
              (c_l i t * d i) • err i t))) =
            -((∑ j : Fin N, (c i j t * adjMat G i j) • Γ.mulVec (err i t - err j t)) +
              (c_l i t * d i) • Γ.mulVec (err i t)) := by
          have hmat : P⁻¹ * B * (-(B.transpose * P⁻¹)) = -Γ := by
            dsimp only [Γ]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat,
            Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
          congr 2
          have hms : ∀ (S : Finset (Fin N)),
              Γ.mulVec (∑ j ∈ S, (c i j t * adjMat G i j) • (err i t - err j t)) =
                ∑ j ∈ S, (c i j t * adjMat G i j) • Γ.mulVec (err i t - err j t) := by
            intro S; induction S using Finset.induction with
            | empty => simp [Matrix.mulVec_zero]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add,
                Matrix.mulVec_smul, ih]
          exact hms Finset.univ
        rw [hlin, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hdot : dotProduct (err i t) (∑ j : Fin N, (c i j t * adjMat G i j) • Γ.mulVec (err i t - err j t)) =
            ∑ j : Fin N, (c i j t * adjMat G i j) * dotProduct (err i t) (Γ.mulVec (err i t - err j t)) := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
        rw [hdot]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : (∑ i : Fin N, ∑ j : Fin N, ((c i j t - β) / κ i j *
          (κ i j * adjMat G i j * dotProduct (x i t - x j t) (Γ.mulVec (x i t - x j t))))) =
        2 * (∑ i : Fin N, ∑ j : Fin N, (c i j t * adjMat G i j) * dotProduct (err i t) (Γ.mulVec (err i t - err j t))) -
        2 * β * (∑ i : Fin N, ∑ j : Fin N, lapMat G i j * dotProduct (err i t) (Γ.mulVec (err j t))) := by
      have hsimp : (∑ i : Fin N, ∑ j : Fin N, ((c i j t - β) / κ i j *
            (κ i j * adjMat G i j * dotProduct (x i t - x j t) (Γ.mulVec (x i t - x j t))))) =
          ∑ i : Fin N, ∑ j : Fin N,
            ((c i j t - β) * adjMat G i j) * dotProduct (err i t - err j t) (Γ.mulVec (err i t - err j t)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [herr_diff i j t]
        have hκne : κ i j ≠ 0 := ne_of_gt (hκ_pos i j)
        field_simp [hκne]
      rw [hsimp]
      rw [symm_edge_quad_eq (fun i j => (c i j t - β) * adjMat G i j)
        (fun i j => by rw [hc_sym i j t ht, adjMat_symm G i j])
        (fun i => by rw [adjMat_diag, mul_zero]) Γ hΓT (fun i => err i t)]
      rw [← adj_diff_eq_lap_sum G Γ (fun i => err i t)]
      have hsplit : (∑ i : Fin N, ∑ j : Fin N,
            ((c i j t - β) * adjMat G i j) * dotProduct (err i t) (Γ.mulVec (err i t - err j t))) =
          (∑ i : Fin N, ∑ j : Fin N, (c i j t * adjMat G i j) * dotProduct (err i t) (Γ.mulVec (err i t - err j t))) -
          β * (∑ i : Fin N, ∑ j : Fin N, adjMat G i j * dotProduct (err i t) (Γ.mulVec (err i t - err j t))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]; ring
    have h3 : (∑ i : Fin N, (2 * (c_l i t - β) / κ_l i *
          (κ_l i * d i * dotProduct (x i t - x₀ t) (Γ.mulVec (x i t - x₀ t))))) =
        2 * (∑ i : Fin N, (c_l i t * d i) * dotProduct (err i t) (Γ.mulVec (err i t))) -
        2 * β * (∑ i : Fin N, d i * dotProduct (err i t) (Γ.mulVec (err i t))) := by
      have hsimp : (∑ i : Fin N, (2 * (c_l i t - β) / κ_l i *
            (κ_l i * d i * dotProduct (x i t - x₀ t) (Γ.mulVec (x i t - x₀ t))))) =
          ∑ i : Fin N, (2 * ((c_l i t * d i) * dotProduct (err i t) (Γ.mulVec (err i t))) -
            2 * β * (d i * dotProduct (err i t) (Γ.mulVec (err i t)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hκne : κ_l i ≠ 0 := ne_of_gt (hκ_l_pos i)
        dsimp only [err]
        field_simp [hκne]
      rw [hsimp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hM_split : (∑ i : Fin N, ∑ j : Fin N, M_ld i j * dotProduct (err i t) (Γ.mulVec (err j t))) =
        (∑ i : Fin N, ∑ j : Fin N, lapMat G i j * dotProduct (err i t) (Γ.mulVec (err j t))) +
        (∑ i : Fin N, d i * dotProduct (err i t) (Γ.mulVec (err i t))) := by
      dsimp only [M_ld]
      simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [Matrix.diagonal_apply]
      · intro j _ hji; simp [Matrix.diagonal_apply, hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2, h3]
    have hbd := hquad_bd (fun i => err i t)
    rw [hM_split] at hbd
    dsimp only [g]
    linarith
  -- V₃(t) ≤ V₃(0) for all t ≥ 0
  have hV₃_le : ∀ t : ℝ, 0 ≤ t → V₃ t ≤ V₃ 0 := fun t ht =>
    antitone_Ici_of_hasDerivAt_nonpos (fun s hs => by
      rcases hV₃_deriv s hs with ⟨v', hd, hle⟩
      exact ⟨v', hd, le_trans hle (by nlinarith [hg_nn s hs])⟩) le_rfl ht
  -- Uniform bounds on err, c_{ij}, c_i
  rcases posDef_exists_lower_bound P⁻¹ hP.inv with ⟨cP, hcP_pos, hcP⟩
  have herr_bdd : ∀ (t : ℝ) (i : Fin N) (a : Fin n), 0 ≤ t → |err i t a| ≤ Real.sqrt (V₃ 0 / cP) + 1 := by
    intro t i a ht
    have h1 : (err i t a) ^ 2 ≤ dotProduct (err i t) (err i t) := by
      rw [dotProduct_self_eq_sum_sq]
      exact Finset.single_le_sum (fun m _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 : cP * dotProduct (err i t) (err i t) ≤ V₃ t := by
      have hterm : dotProduct (err i t) (P⁻¹.mulVec (err i t)) ≤
          ∑ j : Fin N, dotProduct (err j t) (P⁻¹.mulVec (err j t)) :=
        Finset.single_le_sum (fun j _ => posDef_quadForm_nonneg P⁻¹ hP.inv (err j t)) (Finset.mem_univ i)
      have hnn2 : 0 ≤ ∑ r : Fin N, ∑ s : Fin N, (c r s t - β) ^ 2 / (2 * κ r s) :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
          div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hκ_pos r s)))
      have hnn3 : 0 ≤ ∑ r : Fin N, (c_l r t - β) ^ 2 / κ_l r :=
        Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (le_of_lt (hκ_l_pos r))
      have := hcP (err i t)
      dsimp only [V₃]; linarith
    have hsq : (err i t a) ^ 2 ≤ V₃ 0 / cP := by
      rw [le_div_iff₀ hcP_pos]; nlinarith [hV₃_le t ht]
    have habs : |err i t a| ≤ Real.sqrt (V₃ 0 / cP) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    linarith
  have hc_bdd_term : ∀ (i j : Fin N) (t : ℝ), 0 ≤ t →
      |c i j t| ≤ |β| + Real.sqrt (2 * κ i j * V₃ 0) + 1 := by
    intro i j t ht
    have h1 : (c i j t - β) ^ 2 / (2 * κ i j) ≤ V₃ t := by
      have hnn1 : 0 ≤ ∑ r : Fin N, dotProduct (err r t) (P⁻¹.mulVec (err r t)) :=
        Finset.sum_nonneg fun r _ => posDef_quadForm_nonneg P⁻¹ hP.inv (err r t)
      have hnn3 : 0 ≤ ∑ r : Fin N, (c_l r t - β) ^ 2 / κ_l r :=
        Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (le_of_lt (hκ_l_pos r))
      have hterm1 : (c i j t - β) ^ 2 / (2 * κ i j) ≤
          ∑ s : Fin N, (c i s t - β) ^ 2 / (2 * κ i s) :=
        Finset.single_le_sum (f := fun s => (c i s t - β) ^ 2 / (2 * κ i s))
          (fun s _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hκ_pos i s)))) (Finset.mem_univ j)
      have hterm2 : (∑ s : Fin N, (c i s t - β) ^ 2 / (2 * κ i s)) ≤
          ∑ r : Fin N, ∑ s : Fin N, (c r s t - β) ^ 2 / (2 * κ r s) :=
        Finset.single_le_sum (f := fun r => ∑ s : Fin N, (c r s t - β) ^ 2 / (2 * κ r s))
          (fun r _ => Finset.sum_nonneg fun s _ =>
            div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hκ_pos r s)))) (Finset.mem_univ i)
      dsimp only [V₃]; linarith
    have hsq : (c i j t - β) ^ 2 ≤ 2 * κ i j * V₃ 0 := by
      have hκ2 : 0 < 2 * κ i j := by linarith [hκ_pos i j]
      have := (div_le_iff₀ hκ2).mp (le_trans h1 (hV₃_le t ht))
      linarith
    have habs : |c i j t - β| ≤ Real.sqrt (2 * κ i j * V₃ 0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    have htri : |c i j t| ≤ |c i j t - β| + |β| := by
      calc |c i j t| = |(c i j t - β) + β| := by ring_nf
        _ ≤ |c i j t - β| + |β| := abs_add_le _ _
    linarith
  have hcl_bdd_term : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
      |c_l i t| ≤ |β| + Real.sqrt (κ_l i * V₃ 0) + 1 := by
    intro i t ht
    have h1 : (c_l i t - β) ^ 2 / κ_l i ≤ V₃ t := by
      have hnn1 : 0 ≤ ∑ r : Fin N, dotProduct (err r t) (P⁻¹.mulVec (err r t)) :=
        Finset.sum_nonneg fun r _ => posDef_quadForm_nonneg P⁻¹ hP.inv (err r t)
      have hnn2 : 0 ≤ ∑ r : Fin N, ∑ s : Fin N, (c r s t - β) ^ 2 / (2 * κ r s) :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
          div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hκ_pos r s)))
      have hterm : (c_l i t - β) ^ 2 / κ_l i ≤ ∑ r : Fin N, (c_l r t - β) ^ 2 / κ_l r :=
        Finset.single_le_sum (f := fun r => (c_l r t - β) ^ 2 / κ_l r)
          (fun r _ => div_nonneg (sq_nonneg _) (le_of_lt (hκ_l_pos r))) (Finset.mem_univ i)
      dsimp only [V₃]; linarith
    have hsq : (c_l i t - β) ^ 2 ≤ κ_l i * V₃ 0 := by
      have := (div_le_iff₀ (hκ_l_pos i)).mp (le_trans h1 (hV₃_le t ht))
      linarith
    have habs : |c_l i t - β| ≤ Real.sqrt (κ_l i * V₃ 0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    have htri : |c_l i t| ≤ |c_l i t - β| + |β| := by
      calc |c_l i t| = |(c_l i t - β) + β| := by ring_nf
        _ ≤ |c_l i t - β| + |β| := abs_add_le _ _
    linarith
  -- Uniform bound on |g'(t)| for MVT Barbalat
  let Re : ℝ := Real.sqrt (V₃ 0 / cP) + 1
  have hRe_nn : 0 ≤ Re := by linarith [Real.sqrt_nonneg (V₃ 0 / cP)]
  let Rc : ℝ := ∑ i : Fin N, ∑ j : Fin N, (|β| + Real.sqrt (2 * κ i j * V₃ 0) + 1)
  let Rcl : ℝ := ∑ i : Fin N, (|β| + Real.sqrt (κ_l i * V₃ 0) + 1)
  let Rd : ℝ := ∑ i : Fin N, d i
  have hRc_nn : 0 ≤ Rc := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => by
    linarith [abs_nonneg β, Real.sqrt_nonneg (2 * κ r s * V₃ 0)]
  have hRcl_nn : 0 ≤ Rcl := Finset.sum_nonneg fun r _ => by
    linarith [abs_nonneg β, Real.sqrt_nonneg (κ_l r * V₃ 0)]
  have hRd_nn : 0 ≤ Rd := Finset.sum_nonneg fun r _ => hd_nn r
  have hc_ub : ∀ (i j : Fin N) (t : ℝ), 0 ≤ t → |c i j t| ≤ Rc := fun i j t ht => by
    have hnn : ∀ r s : Fin N, 0 ≤ |β| + Real.sqrt (2 * κ r s * V₃ 0) + 1 := fun r s => by
      linarith [abs_nonneg β, Real.sqrt_nonneg (2 * κ r s * V₃ 0)]
    have hle1 : |β| + Real.sqrt (2 * κ i j * V₃ 0) + 1 ≤
        ∑ s : Fin N, (|β| + Real.sqrt (2 * κ i s * V₃ 0) + 1) :=
      Finset.single_le_sum (fun s _ => hnn i s) (Finset.mem_univ j)
    have hle2 : (∑ s : Fin N, (|β| + Real.sqrt (2 * κ i s * V₃ 0) + 1)) ≤ Rc :=
      Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun s _ => hnn r s) (Finset.mem_univ i)
    linarith [hc_bdd_term i j t ht]
  have hcl_ub : ∀ (i : Fin N) (t : ℝ), 0 ≤ t → |c_l i t| ≤ Rcl := fun i t ht => by
    have hnn : ∀ r : Fin N, 0 ≤ |β| + Real.sqrt (κ_l r * V₃ 0) + 1 := fun r => by
      linarith [abs_nonneg β, Real.sqrt_nonneg (κ_l r * V₃ 0)]
    have hle : |β| + Real.sqrt (κ_l i * V₃ 0) + 1 ≤ Rcl :=
      Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ i)
    linarith [hcl_bdd_term i t ht]
  have hd_ub : ∀ i : Fin N, d i ≤ Rd := fun i =>
    Finset.single_le_sum (fun r _ => hd_nn r) (Finset.mem_univ i)
  let Kmat : Matrix (Fin n) (Fin n) ℝ := B * (-(B.transpose * P⁻¹))
  let MA : ℝ := ∑ a : Fin n, ∑ b : Fin n, |A a b|
  let MK : ℝ := ∑ a : Fin n, ∑ b : Fin n, |Kmat a b|
  have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have hMK_nn : 0 ≤ MK := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  let Bvec : ℝ := (N : ℝ) * Rc * (2 * Re) + Rcl * Rd * Re
  have hBvec_nn : 0 ≤ Bvec := by dsimp only [Bvec]; positivity
  let M : ℝ := 1 + 2 * (N : ℝ) * (n : ℝ) * Re * (MA * Re + MK * Bvec)
  have hM_pos : 0 < M := by
    have : 0 ≤ 2 * (N : ℝ) * (n : ℝ) * Re * (MA * Re + MK * Bvec) := by positivity
    dsimp only [M]; linarith
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → ∃ g', HasDerivAt g g' t ∧ -M ≤ g' := by
    intro t ht
    let uvec : Fin N → Fin n → ℝ := fun i =>
      (∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) + (c_l i t * d i) • err i t
    let derr : Fin N → Fin n → ℝ := fun i => A.mulVec (err i t) + Kmat.mulVec (uvec i)
    have hderr : ∀ i : Fin N, HasDerivAt (err i) (derr i) t := fun i => by
      have h := herr_ode i t ht
      simpa only [derr, uvec, Kmat, Matrix.mulVec_mulVec] using h
    refine ⟨∑ i : Fin N, 2 * dotProduct (err i t) (derr i),
      HasDerivAt.fun_sum fun i _ => hasDerivAt_dotProduct_self (hderr i), ?_⟩
    have huvec_bd : ∀ (i : Fin N) (b : Fin n), |uvec i b| ≤ Bvec := by
      intro i b
      dsimp only [uvec]
      rw [Pi.add_apply]
      have h1 : |(∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) b| ≤ (N : ℝ) * Rc * (2 * Re) := by
        rw [Finset.sum_apply]
        calc |∑ j : Fin N, ((c i j t * adjMat G i j) • (err i t - err j t)) b|
            ≤ ∑ j : Fin N, |((c i j t * adjMat G i j) • (err i t - err j t)) b| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin N, Rc * (2 * Re) := Finset.sum_le_sum fun j _ => by
              simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul]
              have hadj : |adjMat G i j| ≤ 1 := by
                simp only [adjMat, Matrix.of_apply]; split_ifs <;> norm_num
              have hdiff : |err i t b - err j t b| ≤ 2 * Re := by
                calc |err i t b - err j t b| ≤ |err i t b| + |err j t b| := abs_sub _ _
                  _ ≤ Re + Re := add_le_add (herr_bdd t i b ht) (herr_bdd t j b ht)
                  _ = 2 * Re := by ring
              have hca : |c i j t| * |adjMat G i j| ≤ Rc := by
                calc |c i j t| * |adjMat G i j| ≤ Rc * 1 :=
                      mul_le_mul (hc_ub i j t ht) hadj (abs_nonneg _) hRc_nn
                  _ = Rc := mul_one _
              exact mul_le_mul hca hdiff (abs_nonneg _) hRc_nn
          _ = (N : ℝ) * Rc * (2 * Re) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h2 : |((c_l i t * d i) • err i t) b| ≤ Rcl * Rd * Re := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hd_nn i)]
        have hcd : |c_l i t| * d i ≤ Rcl * Rd :=
          mul_le_mul (hcl_ub i t ht) (hd_ub i) (hd_nn i) hRcl_nn
        exact mul_le_mul hcd (herr_bdd t i b ht) (abs_nonneg _) (mul_nonneg hRcl_nn hRd_nn)
      calc |(∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) b + ((c_l i t * d i) • err i t) b|
          ≤ |(∑ j : Fin N, (c i j t * adjMat G i j) • (err i t - err j t)) b| + |((c_l i t * d i) • err i t) b| :=
            abs_add_le _ _
        _ ≤ Bvec := add_le_add h1 h2
    have hderr_bd : ∀ (i : Fin N) (a : Fin n), |derr i a| ≤ MA * Re + MK * Bvec := fun i a => by
      dsimp only [derr]
      rw [Pi.add_apply]
      have h1 : |A.mulVec (err i t) a| ≤ MA * Re := abs_mulVec_le A (err i t) hRe_nn (fun b => herr_bdd t i b ht) a
      have h2 : |Kmat.mulVec (uvec i) a| ≤ MK * Bvec := abs_mulVec_le Kmat (uvec i) hBvec_nn (huvec_bd i) a
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hsum_abs : |∑ i : Fin N, 2 * dotProduct (err i t) (derr i)| ≤ M := by
      have h1 := abs_sum_two_dotProduct_le (fun i => err i t) derr hRe_nn (fun i a => herr_bdd t i a ht) hderr_bd
      dsimp only [M]; linarith
    linarith [(abs_le.mp hsum_abs).1]
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) :=
    barbalat_mvt hδ_pos hM_pos hV₃_nn hg_nn hV₃_deriv hg_deriv
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine tendsto_euclidNorm_of_sq_tendsto_zero ?_
    refine squeeze_zero (fun t => dotProduct_self_nonneg (err i t)) (fun t => ?_) hg_tendsto
    exact Finset.single_le_sum (fun m _ => dotProduct_self_nonneg (err m t)) (Finset.mem_univ i)
  · intro i j
    refine tendsto_of_monotone_bddAbove (fun a b ha hab => ?_)
      ⟨|β| + Real.sqrt (2 * κ i j * V₃ 0) + 1, fun t ht => (abs_le.mp (hc_bdd_term i j t ht)).2⟩
    exact monotone_Ici_of_hasDerivAt_nonneg (fun s hs => ⟨_, hc_ode i j s hs,
      mul_nonneg (mul_nonneg (le_of_lt (hκ_pos i j)) (adjMat_nonneg G i j))
        (dotProduct_mulVec_Gamma_nonneg P hP B (x i s - x j s))⟩) ha hab
  · intro i
    refine tendsto_of_monotone_bddAbove (fun a b ha hab => ?_)
      ⟨|β| + Real.sqrt (κ_l i * V₃ 0) + 1, fun t ht => (abs_le.mp (hcl_bdd_term i t ht)).2⟩
    exact monotone_Ici_of_hasDerivAt_nonneg (fun s hs => ⟨_, hc_l_ode i s hs,
      mul_nonneg (mul_nonneg (le_of_lt (hκ_l_pos i)) (hd_nn i))
        (dotProduct_mulVec_Gamma_nonneg P hP B (x i s - x₀ s))⟩) ha hab

end Audit.A6844
