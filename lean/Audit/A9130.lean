import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9130

-- Partial resubmission for arXiv:0906.2220 (A8196) — 2 disputed claims only:
--   claim_1 : Theorem 2 (theo:main)   — printed statement without silent As ≠ 0, Bs ≠ 0 [refuted]
--   claim_2 : Corollary 3 (corl:deginc) — printed statement without silent As ≠ 0, Bs ≠ 0 [refuted]
-- Counterexample for both claims (zero junk values, all denominators strictly positive):
--   n = 1, As = (1 : Matrix (Fin 1) (Fin 1) ℝ), Bs = (0 : Matrix (Fin 1) (Fin 1) ℝ).
--   Here mu As = 1 > 0, xi Bs = 0, degMax As = 1 > 0, inc Bs = 0,
--   so every denominator is strictly positive (1, 2), the open interval is (0, 1),
--   and the claimed interior point γ = sqrt 0 = 0 fails 0 < 0.

open scoped RealInnerProductSpace Matrix

/-- Spectral norm (operator L2 norm) of a real square matrix. -/
noncomputable def specNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖

/-- Entrywise maximum absolute value norm of a real square matrix. -/
noncomputable def entryMaxNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup fun p : Fin n × Fin n => ‖M p.1 p.2‖₊ : NNReal) : ℝ)

/-- Entrywise L1 norm of a real square matrix. -/
noncomputable def entryL1Norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |M i j|

/-- Nuclear norm (sum of singular values) of a real square matrix. -/
noncomputable def nuclearNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, (Matrix.toEuclideanLin M).singularValues i

/-- Tangent space to the sparse variety at M: matrices supported within support(M). -/
def omegaSpace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {N | ∀ i j, M i j = 0 → N i j = 0}
  add_mem' := by
    intro A B hA hB i j h
    simp [hA i j h, hB i j h]
  zero_mem' := by
    intro i j _
    rfl
  smul_mem' := by
    intro c A hA i j h
    simp [hA i j h]

/-- Column space of a real square matrix inside EuclideanSpace. -/
noncomputable def colSpace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (Matrix.toEuclideanLin M)

/-- Row space of a real square matrix inside EuclideanSpace. -/
noncomputable def rowSpace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (Matrix.toEuclideanLin Mᵀ)

/-- Matrix representation of the orthogonal projection onto the column space of M. -/
noncomputable def projCol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (colSpace M).starProjection

/-- Matrix representation of the orthogonal projection onto the row space of M. -/
noncomputable def projRow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (rowSpace M).starProjection

/-- Orthogonal projection onto the low-rank tangent space T(M). -/
noncomputable def projT {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  projCol M * N + N * projRow M - projCol M * N * projRow M

/-- Tangent space to the low-rank variety at M. -/
noncomputable def tangentSpace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {N | projT M N = N}
  add_mem' := by
    intro A B hA hB
    have hlin : projT M (A + B) = projT M A + projT M B := by
      unfold projT
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    rw [Set.mem_ofPred_eq, hlin, hA, hB]
  zero_mem' := by
    simp [projT]
  smul_mem' := by
    intro c A hA
    have hlin : projT M (c • A) = c • projT M A := by
      unfold projT
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
    rw [Set.mem_ofPred_eq, hlin, hA]

/-- Sparse tangent-space incoherence parameter mu(M). -/
noncomputable def mu {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ N ∈ omegaSpace M, entryMaxNorm N ≤ 1 ∧ r = specNorm N}

/-- Low-rank tangent-space incoherence parameter xi(M). -/
noncomputable def xi {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ N ∈ tangentSpace M, specNorm N ≤ 1 ∧ r = entryMaxNorm N}

/-- Unique global optimality of (As, Bs) for minimizing gamma * ||A||_1 + ||B||_* s.t. A + B = C. -/
def IsUniqueSDPMin {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (As Bs : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  As + Bs = C ∧ ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    A + B = C → (A, B) ≠ (As, Bs) →
      γ * entryL1Norm As + nuclearNorm Bs < γ * entryL1Norm A + nuclearNorm B

/-- Number of nonzero entries in row i of A. -/
noncomputable def rowDeg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => A i j ≠ 0).card

/-- Number of nonzero entries in column j of A. -/
noncomputable def colDeg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => A i j ≠ 0).card

/-- Maximum number of nonzero entries per row or column of A. -/
noncomputable def degMax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Finset.univ.sup fun i : Fin n => max (rowDeg A i) (colDeg A i)

/-- Subspace incoherence beta(S) = max_i ||P_S e_i||_2. -/
noncomputable def subspaceBeta {n : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ((Finset.univ.sup fun i : Fin n =>
    ‖S.starProjection (EuclideanSpace.single i (1 : ℝ))‖₊ : NNReal) : ℝ)

/-- Matrix row/column space incoherence inc(B) = max(beta(row(B)), beta(col(B))). -/
noncomputable def inc {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max (subspaceBeta (rowSpace B)) (subspaceBeta (colSpace B))

/-- Theorem 2 (theo:main), faithful to printed text (no unstated As ≠ 0 or Bs ≠ 0 hypotheses). -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (As Bs : Matrix (Fin n) (Fin n) ℝ),
    mu As * xi Bs < 1 / 6 →
    (∀ γ : ℝ,
      xi Bs / (1 - 4 * mu As * xi Bs) < γ →
      γ < (1 - 3 * mu As * xi Bs) / mu As →
      IsUniqueSDPMin (As + Bs) γ As Bs) ∧
    (xi Bs / (1 - 4 * mu As * xi Bs) < Real.sqrt (3 * xi Bs / (2 * mu As)) ∧
     Real.sqrt (3 * xi Bs / (2 * mu As)) < (1 - 3 * mu As * xi Bs) / mu As)

/-- Corollary 3 (corl:deginc), faithful to printed text (no unstated As ≠ 0 or Bs ≠ 0 hypotheses). -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (As Bs : Matrix (Fin n) (Fin n) ℝ),
    (degMax As : ℝ) * inc Bs < 1 / 12 →
    (∀ γ : ℝ,
      2 * inc Bs / (1 - 8 * (degMax As : ℝ) * inc Bs) < γ →
      γ < (1 - 6 * (degMax As : ℝ) * inc Bs) / (degMax As : ℝ) →
      IsUniqueSDPMin (As + Bs) γ As Bs) ∧
    (2 * inc Bs / (1 - 8 * (degMax As : ℝ) * inc Bs) < Real.sqrt (3 * inc Bs / (degMax As : ℝ)) ∧
     Real.sqrt (3 * inc Bs / (degMax As : ℝ)) < (1 - 6 * (degMax As : ℝ) * inc Bs) / (degMax As : ℝ))

-- ============================================================================
-- Helper lemmas for the counterexample (n = 1, As = 1, Bs = 0)
-- ============================================================================

private lemma entryMaxNorm_fin1 (N : Matrix (Fin 1) (Fin 1) ℝ) :
    entryMaxNorm N = |N 0 0| := by
  unfold entryMaxNorm
  have huniv : (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} := by
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j
    simp
  rw [huniv, Finset.sup_singleton]
  simp [Real.norm_eq_abs]

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

private lemma specNorm_fin1 (N : Matrix (Fin 1) (Fin 1) ℝ) :
    specNorm N = |N 0 0| := by
  unfold specNorm
  let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) N
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound T (abs_nonneg (N 0 0)) fun x => ?_
    rw [norm_fin1, norm_fin1]
    have hx : (T x) 0 = N 0 0 * x 0 := by
      change (N *ᵥ x.ofLp) 0 = N 0 0 * x 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    rw [hx, abs_mul]
  · let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hle : ‖T e0‖ ≤ ‖T‖ * ‖e0‖ := ContinuousLinearMap.le_opNorm T e0
    have hTe0 : (T e0) 0 = N 0 0 := by
      change (N *ᵥ e0.ofLp) 0 = N 0 0
      simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    rw [norm_fin1, hTe0, he0, mul_one] at hle
    exact hle

private lemma mu_one_fin1 : mu (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  unfold mu
  let S : Set ℝ := {r : ℝ | ∃ N ∈ omegaSpace (1 : Matrix (Fin 1) (Fin 1) ℝ),
    entryMaxNorm N ≤ 1 ∧ r = specNorm N}
  change sSup S = 1
  have h1mem : (1 : ℝ) ∈ S := by
    refine ⟨1, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i
      fin_cases j
      simp at hij
    · simp [entryMaxNorm_fin1]
    · simp [specNorm_fin1]
  have hle : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨N, _, hmax, rfl⟩
    rw [specNorm_fin1]
    simpa [entryMaxNorm_fin1] using hmax
  exact le_antisymm (csSup_le ⟨1, h1mem⟩ hle) (le_csSup ⟨1, hle⟩ h1mem)

private lemma colSpace_zero {n : ℕ} : colSpace (0 : Matrix (Fin n) (Fin n) ℝ) = ⊥ := by
  unfold colSpace
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  ext i
  change ((0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) i = 0
  simp

private lemma rowSpace_zero {n : ℕ} : rowSpace (0 : Matrix (Fin n) (Fin n) ℝ) = ⊥ := by
  unfold rowSpace
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  ext i
  change (((0 : Matrix (Fin n) (Fin n) ℝ)ᵀ) *ᵥ x.ofLp) i = 0
  simp

private lemma starProjection_eq_zero_of_eq_bot {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hS : S = ⊥) :
    S.starProjection = 0 := by
  subst hS
  apply ContinuousLinearMap.ext
  intro x
  exact (Submodule.mem_bot ℝ).mp
    ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).orthogonalProjection x).2

private lemma entryMaxNorm_zero {n : ℕ} :
    entryMaxNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  unfold entryMaxNorm
  exact le_antisymm
    (by
      have h : (Finset.univ.sup fun p : Fin n × Fin n =>
          ‖(0 : Matrix (Fin n) (Fin n) ℝ) p.1 p.2‖₊) ≤ 0 :=
        Finset.sup_le fun p _ => by simp
      exact_mod_cast h)
    (NNReal.coe_nonneg _)

private lemma projCol_zero {n : ℕ} : projCol (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  unfold projCol
  rw [starProjection_eq_zero_of_eq_bot _ colSpace_zero]
  simp

private lemma projRow_zero {n : ℕ} : projRow (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  unfold projRow
  rw [starProjection_eq_zero_of_eq_bot _ rowSpace_zero]
  simp

private lemma projT_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    projT (0 : Matrix (Fin n) (Fin n) ℝ) N = 0 := by
  simp [projT, projCol_zero, projRow_zero]

private lemma xi_zero_eq_zero {n : ℕ} : xi (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  unfold xi
  let S : Set ℝ := {r : ℝ | ∃ N ∈ tangentSpace (0 : Matrix (Fin n) (Fin n) ℝ),
    specNorm N ≤ 1 ∧ r = entryMaxNorm N}
  change sSup S = 0
  have hS : S = {0} := by
    ext r
    constructor
    · rintro ⟨N, hN, _, rfl⟩
      have hN0 : N = 0 := by
        have hproj : projT (0 : Matrix (Fin n) (Fin n) ℝ) N = N := hN
        rw [projT_zero] at hproj
        exact hproj.symm
      subst hN0
      exact entryMaxNorm_zero
    · rintro rfl
      refine ⟨0, (tangentSpace _).zero_mem, ?_, ?_⟩
      · unfold specNorm
        rw [map_zero, norm_zero]
        norm_num
      · exact entryMaxNorm_zero.symm
  rw [hS, csSup_singleton]

private lemma degMax_one_fin1 : degMax (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    fin_cases i
    simp
  have hrow : rowDeg (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 1 := by
    unfold rowDeg
    rw [huniv, Finset.filter_singleton, if_pos (by simp [Matrix.one_apply_eq])]
    simp
  have hcol : colDeg (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 1 := by
    unfold colDeg
    rw [huniv, Finset.filter_singleton, if_pos (by simp [Matrix.one_apply_eq])]
    simp
  unfold degMax
  rw [huniv, Finset.sup_singleton, hrow, hcol]
  simp

private lemma inc_zero_eq_zero {n : ℕ} : inc (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  unfold inc subspaceBeta
  rw [starProjection_eq_zero_of_eq_bot _ rowSpace_zero,
      starProjection_eq_zero_of_eq_bot _ colSpace_zero]
  simp

-- ============================================================================
-- Refutations (zero junk values: mu 1 = 1 > 0, degMax 1 = 1 > 0, xi 0 = 0, inc 0 = 0)
-- ============================================================================

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hlt : mu (1 : Matrix (Fin 1) (Fin 1) ℝ) * xi (0 : Matrix (Fin 1) (Fin 1) ℝ) < 1 / 6 := by
    rw [mu_one_fin1, xi_zero_eq_zero]
    norm_num
  have hlo := (h 1 1 0 hlt).2.1
  rw [mu_one_fin1, xi_zero_eq_zero] at hlo
  norm_num at hlo

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hlt : (degMax (1 : Matrix (Fin 1) (Fin 1) ℝ) : ℝ) *
      inc (0 : Matrix (Fin 1) (Fin 1) ℝ) < 1 / 12 := by
    rw [degMax_one_fin1, inc_zero_eq_zero]
    norm_num
  have hlo := (h 1 1 0 hlt).2.1
  rw [degMax_one_fin1, inc_zero_eq_zero] at hlo
  norm_num at hlo

end Audit.A9130
