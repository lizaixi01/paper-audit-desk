import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8196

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

/-- Frobenius inner product of two real square matrices. -/
def matInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Entrywise sign matrix: +1 if positive, -1 if negative, 0 if zero. -/
noncomputable def signMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if 0 < A i j then 1 else if A i j < 0 then -1 else 0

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

/-- Orthogonal projection onto omegaSpace(M). -/
noncomputable def projOmega {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if M i j ≠ 0 then N i j else 0

/-- Orthogonal projection onto the complement of omegaSpace(M). -/
noncomputable def projOmegaComp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  N - projOmega M N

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

/-- Orthogonal projection onto the orthogonal complement of T(M). -/
noncomputable def projTPerp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - projCol M) * N * (1 - projRow M)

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

/-- Minimum number of nonzero entries per row or column of A. -/
noncomputable def degMin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.inf' h fun i : Fin n => min (rowDeg A i) (colDeg A i)
  else 0

/-- Subspace incoherence beta(S) = max_i ||P_S e_i||_2. -/
noncomputable def subspaceBeta {n : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ((Finset.univ.sup fun i : Fin n =>
    ‖S.starProjection (EuclideanSpace.single i (1 : ℝ))‖₊ : NNReal) : ℝ)

/-- Matrix row/column space incoherence inc(B) = max(beta(row(B)), beta(col(B))). -/
noncomputable def inc {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max (subspaceBeta (rowSpace B)) (subspaceBeta (colSpace B))

-- Basic lemmas on entryMaxNorm, entryL1Norm, matInner

private lemma entryMaxNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ entryMaxNorm M :=
  NNReal.coe_nonneg _

private lemma abs_le_entryMaxNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ entryMaxNorm M := by
  have h : ‖M i j‖₊ ≤ Finset.univ.sup fun p : Fin n × Fin n => ‖M p.1 p.2‖₊ :=
    Finset.le_sup (f := fun p : Fin n × Fin n => ‖M p.1 p.2‖₊) (Finset.mem_univ (i, j))
  exact_mod_cast h

private lemma entryMaxNorm_le_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    entryMaxNorm M ≤ c ↔ ∀ i j : Fin n, |M i j| ≤ c := by
  constructor
  · intro h i j
    exact (abs_le_entryMaxNorm M i j).trans h
  · intro h
    unfold entryMaxNorm
    have hsup : (Finset.univ.sup fun p : Fin n × Fin n => ‖M p.1 p.2‖₊) ≤ ⟨c, hc⟩ :=
      Finset.sup_le fun p _ => by
        change |M p.1 p.2| ≤ c
        exact h p.1 p.2
    exact_mod_cast hsup

private lemma entryMaxNorm_zero {n : ℕ} :
    entryMaxNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  apply le_antisymm
  · rw [entryMaxNorm_le_iff _ le_rfl]
    intro i j
    simp
  · exact entryMaxNorm_nonneg _

private lemma entryMaxNorm_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    entryMaxNorm M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have h1 : |M i j| ≤ 0 := by simpa [h] using abs_le_entryMaxNorm M i j
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  · rintro rfl
    exact entryMaxNorm_zero

private lemma entryMaxNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    entryMaxNorm (A + B) ≤ entryMaxNorm A + entryMaxNorm B := by
  rw [entryMaxNorm_le_iff _ (add_nonneg (entryMaxNorm_nonneg A) (entryMaxNorm_nonneg B))]
  intro i j
  calc |A i j + B i j| ≤ |A i j| + |B i j| := abs_add_le _ _
    _ ≤ entryMaxNorm A + entryMaxNorm B :=
      add_le_add (abs_le_entryMaxNorm A i j) (abs_le_entryMaxNorm B i j)

private lemma entryMaxNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    entryMaxNorm (c • A) = |c| * entryMaxNorm A := by
  apply le_antisymm
  · rw [entryMaxNorm_le_iff _ (mul_nonneg (abs_nonneg c) (entryMaxNorm_nonneg A))]
    intro i j
    change |c * A i j| ≤ |c| * entryMaxNorm A
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_entryMaxNorm A i j) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, entryMaxNorm_zero]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, entryMaxNorm_le_iff _ (div_nonneg (entryMaxNorm_nonneg _) hpos.le)]
      intro i j
      rw [le_div_iff₀' hpos]
      have h1 := abs_le_entryMaxNorm (c • A) i j
      simpa [abs_mul] using h1

private lemma entryMaxNorm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    entryMaxNorm (-A) = entryMaxNorm A := by
  simpa using entryMaxNorm_smul (-1) A

private lemma entryL1Norm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ entryL1Norm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma entryL1Norm_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    entryL1Norm M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, |M i j'| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp
        h i (Finset.mem_univ i)
    have hj : |M i j| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hi j (Finset.mem_univ j)
    exact abs_eq_zero.mp hj
  · rintro rfl
    simp [entryL1Norm]

private lemma entryL1Norm_pos_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ≠ 0) :
    0 < entryL1Norm M :=
  lt_of_le_of_ne (entryL1Norm_nonneg M) (fun h => hM ((entryL1Norm_eq_zero_iff M).mp h.symm))

private lemma matInner_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner A B = matInner B A := by
  unfold matInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma matInner_add_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matInner (A + B) C = matInner A C + matInner B C := by
  simp [matInner, add_mul, Finset.sum_add_distrib]

private lemma matInner_add_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matInner A (B + C) = matInner A B + matInner A C := by
  rw [matInner_comm, matInner_add_left, matInner_comm B A, matInner_comm C A]

private lemma matInner_sub_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matInner (A - B) C = matInner A C - matInner B C := by
  simp [matInner, sub_mul, Finset.sum_sub_distrib]

private lemma matInner_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matInner A (B - C) = matInner A B - matInner A C := by
  rw [matInner_comm, matInner_sub_left, matInner_comm B A, matInner_comm C A]

private lemma matInner_neg_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (-A) B = -matInner A B := by
  simp [matInner, Finset.sum_neg_distrib]

private lemma matInner_neg_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner A (-B) = -matInner A B := by
  simp [matInner, Finset.sum_neg_distrib]

private lemma matInner_zero_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    matInner 0 B = 0 := by
  simp [matInner]

private lemma matInner_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matInner A 0 = 0 := by
  simp [matInner]

private lemma matInner_smul_left {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (c • A) B = c * matInner A B := by
  simp [matInner, mul_assoc, Finset.mul_sum]

private lemma matInner_self_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matInner A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma matInner_self_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, A i j' * A i j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp
        h i (Finset.mem_univ i)
    have hj : A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl
    simp [matInner]

private lemma abs_matInner_le_entryMaxNorm_mul_entryL1Norm {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    |matInner A B| ≤ entryMaxNorm A * entryL1Norm B := by
  unfold matInner entryL1Norm
  calc |∑ i : Fin n, ∑ j : Fin n, A i j * B i j|
      ≤ ∑ i : Fin n, |∑ j : Fin n, A i j * B i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j * B i j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, ∑ j : Fin n, |A i j| * |B i j| := by
      simp_rw [abs_mul]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, entryMaxNorm A * |B i j| :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (abs_le_entryMaxNorm A i j) (abs_nonneg _)
    _ = entryMaxNorm A * ∑ i : Fin n, ∑ j : Fin n, |B i j| := by
      simp_rw [← Finset.mul_sum]

private lemma matInner_eq_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner A B = Matrix.trace (Aᵀ * B) := by
  simp [matInner, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_comm

private lemma matInner_mul_left_symm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (P * A) B = matInner A (P * B) := by
  rw [matInner_eq_trace, matInner_eq_trace, Matrix.transpose_mul, hP, Matrix.mul_assoc]

private lemma matInner_mul_right_symm {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = R)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (A * R) B = matInner A (B * R) := by
  rw [matInner_eq_trace, matInner_eq_trace, Matrix.transpose_mul, hR,
      Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

private lemma toEuclideanLin_ofLp_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := rfl

private lemma single_ofLp_eq {n : ℕ} (i j : Fin n) :
    (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 := by
  show (Pi.single j (1 : ℝ) : Fin n → ℝ) i = if i = j then 1 else 0
  simp [Pi.single_apply]

private lemma onb_inner_eq_ite {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    ⟪b i, b j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [real_inner_self_eq_norm_sq, b.orthonormal.1]
  · simp [h, b.orthonormal.2 h]

private lemma starProjection_inner_comm {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, S.starProjection y⟫ = ⟪S.starProjection x, y⟫ :=
  (S.starProjection_isSymmetric x y).symm

private lemma matInner_eq_sum_inner_onb {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner A B = ∑ i : Fin n, ⟪Matrix.toEuclideanLin A (b i), Matrix.toEuclideanLin B (b i)⟫ := by
  have hcol : ∀ j : Fin n,
      ⟪Matrix.toEuclideanLin A (EuclideanSpace.single j (1 : ℝ)),
       Matrix.toEuclideanLin B (EuclideanSpace.single j (1 : ℝ))⟫ = ∑ i : Fin n, A i j * B i j := by
    intro j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp_eq,
      Matrix.mulVec, dotProduct, single_ofLp_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsum : matInner A B =
      ∑ j : Fin n,
        ⟪Matrix.toEuclideanLin A (EuclideanSpace.single j (1 : ℝ)),
         Matrix.toEuclideanLin B (EuclideanSpace.single j (1 : ℝ))⟫ := by
    simp_rw [hcol]
    unfold matInner
    exact Finset.sum_comm
  rw [hsum]
  have hexp : ∀ j : Fin n,
      EuclideanSpace.single j (1 : ℝ) = ∑ i : Fin n, ⟪b i, EuclideanSpace.single j (1 : ℝ)⟫ • b i :=
    fun j => (b.sum_repr' (EuclideanSpace.single j (1 : ℝ))).symm
  have h1 : ∀ j : Fin n,
      ⟪Matrix.toEuclideanLin A (EuclideanSpace.single j (1 : ℝ)),
       Matrix.toEuclideanLin B (EuclideanSpace.single j (1 : ℝ))⟫ =
      ∑ i : Fin n, ∑ k : Fin n,
        ⟪b i, EuclideanSpace.single j (1 : ℝ)⟫ * ⟪b k, EuclideanSpace.single j (1 : ℝ)⟫ *
          ⟪Matrix.toEuclideanLin A (b i), Matrix.toEuclideanLin B (b k)⟫ := by
    intro j
    conv_lhs => rw [hexp j]
    rw [map_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hparseval : ∀ k : Fin n,
      ∑ j : Fin n, ⟪b i, EuclideanSpace.single j 1⟫ * ⟪b k, EuclideanSpace.single j 1⟫ =
        ⟪b i, b k⟫ := by
    intro k
    have h1' : ∀ j : Fin n,
        ⟪b i, EuclideanSpace.single j (1 : ℝ)⟫ = (b i).ofLp j := by
      intro j
      simp [PiLp.inner_apply, single_ofLp_eq]
    have h2' : ∀ j : Fin n,
        ⟪b k, EuclideanSpace.single j (1 : ℝ)⟫ = (b k).ofLp j := by
      intro j
      simp [PiLp.inner_apply, single_ofLp_eq]
    simp_rw [h1', h2', PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [← Finset.sum_mul, hparseval, onb_inner_eq_ite]
  simp

-- Basic lemmas on specNorm

private lemma toEuclideanCLM_coe {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) x = Matrix.toEuclideanLin M x := rfl

private lemma specNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ specNorm M :=
  norm_nonneg _

private lemma specNorm_zero {n : ℕ} : specNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [specNorm]

private lemma specNorm_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : specNorm (-M) = specNorm M := by
  simp [specNorm]

private lemma specNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (A + B) ≤ specNorm A + specNorm B := by
  unfold specNorm
  rw [map_add]
  exact norm_add_le _ _

private lemma specNorm_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (c • M) = |c| * specNorm M := by
  unfold specNorm
  rw [map_smul, norm_smul, Real.norm_eq_abs]

private lemma specNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (A * B) ≤ specNorm A * specNorm B := by
  unfold specNorm
  rw [map_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

private lemma specNorm_le_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin M x‖ ≤ c * ‖x‖) :
    specNorm M ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma norm_toEuclideanLin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin M x‖ ≤ specNorm M * ‖x‖ :=
  ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) x

private lemma specNorm_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm M = 0 ↔ M = 0 := by
  unfold specNorm
  rw [norm_eq_zero]
  exact ⟨fun h => (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective (by simpa using h),
         fun h => by simp [h]⟩

private lemma specNorm_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm Mᵀ = specNorm M := by
  unfold specNorm
  have hstar : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Mᵀ =
      star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) := by
    have h1 := map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) M
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  rw [hstar]
  change ‖ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M)‖ = _
  exact ContinuousLinearMap.adjoint.norm_map _

private lemma apply_eq_inner_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    M i j = ⟪EuclideanSpace.single i (1 : ℝ),
      Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp_eq,
    Matrix.mulVec, dotProduct, single_ofLp_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq]

private lemma abs_apply_le_specNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ specNorm M := by
  rw [apply_eq_inner_single M i j]
  calc |⟪EuclideanSpace.single i (1 : ℝ),
          Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))⟫|
      ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ *
          ‖Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ 1 * (specNorm M * ‖EuclideanSpace.single j (1 : ℝ)‖) := by
        gcongr
        · simp [PiLp.norm_single]
        · exact norm_toEuclideanLin_le M _
    _ = specNorm M := by simp [PiLp.norm_single]

private lemma entryMaxNorm_le_specNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    entryMaxNorm M ≤ specNorm M :=
  (entryMaxNorm_le_iff M (specNorm_nonneg M)).mpr (abs_apply_le_specNorm M)

private lemma specNorm_le_nat_mul_entryMaxNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm M ≤ (n : ℝ) * entryMaxNorm M := by
  refine specNorm_le_bound M (mul_nonneg (Nat.cast_nonneg n) (entryMaxNorm_nonneg M)) fun x => ?_
  have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ ((n : ℝ) * entryMaxNorm M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin n,
        ‖(Matrix.toEuclideanLin M x).ofLp i‖ ^ 2 ≤ (n : ℝ) * entryMaxNorm M ^ 2 * ‖x‖ ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      change (∑ j : Fin n, M i j * x.ofLp j) ^ 2 ≤ _
      calc (∑ j : Fin n, M i j * x.ofLp j) ^ 2
          ≤ (∑ j : Fin n, (M i j) ^ 2) * (∑ j : Fin n, (x.ofLp j) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ (∑ _j : Fin n, entryMaxNorm M ^ 2) * ‖x‖ ^ 2 := by
            have hnormx : ∑ j : Fin n, (x.ofLp j) ^ 2 = ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Real.norm_eq_abs, sq_abs]
            rw [hnormx]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs (M i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_entryMaxNorm M i j) 2
        _ = (n : ℝ) * entryMaxNorm M ^ 2 * ‖x‖ ^ 2 := by
            simp
    calc ∑ i : Fin n, ‖(Matrix.toEuclideanLin M x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (n : ℝ) * entryMaxNorm M ^ 2 * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = ((n : ℝ) * entryMaxNorm M * ‖x‖) ^ 2 := by
          simp
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (entryMaxNorm_nonneg M)) (norm_nonneg x))

private lemma specNorm_vecMulVec_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    specNorm (Matrix.vecMulVec u.ofLp v.ofLp) ≤ ‖u‖ * ‖v‖ := by
  refine specNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) fun x => ?_
  have heq : Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp v.ofLp) x = ⟪v, x⟫ • u := by
    ext i
    simp only [toEuclideanLin_ofLp_eq, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
      PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq, norm_smul, Real.norm_eq_abs]
  calc |⟪v, x⟫| * ‖u‖
      ≤ (‖v‖ * ‖x‖) * ‖u‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

-- Projections and tangent spaces

private lemma starProjection_symm_mat {n : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection)ᵀ =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection := by
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
  let P := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection
  have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Pᵀ =
      star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P) := by
    have := map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) P
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Pᵀ =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P
  rw [h1]
  have h2 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P = S.starProjection := by simp [P]
  rw [h2]
  exact isSelfAdjoint_starProjection S

private lemma starProjection_mul_self_mat {n : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection) *
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection) =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection := by
  rw [← map_mul]
  congr 1
  exact ContinuousLinearMap.ext fun x =>
    S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)

private lemma specNorm_starProjection_le_one {n : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    specNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection) ≤ 1 := by
  refine specNorm_le_bound _ zero_le_one fun x => ?_
  have h : Matrix.toEuclideanLin
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection) x =
      S.starProjection x := by
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection) x = _
    simp
  rw [h, one_mul]
  exact S.norm_starProjection_apply_le x

private lemma specNorm_one_sub_starProjection_le_one {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    specNorm (1 - (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection) ≤ 1 := by
  refine specNorm_le_bound _ zero_le_one fun x => ?_
  have h : Matrix.toEuclideanLin
      (1 - (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection) x =
      Sᗮ.starProjection x := by
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (1 - (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm S.starProjection) x = _
    simp [map_sub, map_one, Submodule.starProjection_orthogonal]
  rw [h, one_mul]
  exact Sᗮ.norm_starProjection_apply_le x

private lemma projCol_symm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (projCol M)ᵀ = projCol M :=
  starProjection_symm_mat (colSpace M)

private lemma projRow_symm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (projRow M)ᵀ = projRow M :=
  starProjection_symm_mat (rowSpace M)

private lemma projCol_idemp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    projCol M * projCol M = projCol M :=
  starProjection_mul_self_mat (colSpace M)

private lemma projRow_idemp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    projRow M * projRow M = projRow M :=
  starProjection_mul_self_mat (rowSpace M)

private lemma specNorm_projCol_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (projCol M) ≤ 1 :=
  specNorm_starProjection_le_one (colSpace M)

private lemma specNorm_projRow_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (projRow M) ≤ 1 :=
  specNorm_starProjection_le_one (rowSpace M)

private lemma specNorm_one_sub_projCol_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (1 - projCol M) ≤ 1 :=
  specNorm_one_sub_starProjection_le_one (colSpace M)

private lemma specNorm_one_sub_projRow_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (1 - projRow M) ≤ 1 :=
  specNorm_one_sub_starProjection_le_one (rowSpace M)

private lemma toEuclideanLin_projCol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (projCol M) x = (colSpace M).starProjection x := by
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projCol M) x = _
  simp [projCol]

private lemma toEuclideanLin_projRow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (projRow M) x = (rowSpace M).starProjection x := by
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projRow M) x = _
  simp [projRow]

private lemma projCol_mul_eq_self_of_col {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin n), Matrix.toEuclideanLin N x ∈ colSpace M) :
    projCol M * N = N := by
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
  ext x i
  have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projCol M * N) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N x := by
    rw [map_mul, ContinuousLinearMap.mul_apply, toEuclideanCLM_coe, toEuclideanCLM_coe,
        toEuclideanLin_projCol]
    exact (colSpace M).starProjection_eq_self_iff.mpr (h x)
  exact congr_fun (congr_arg WithLp.ofLp h1) i

private lemma mul_projRow_eq_self_of_row {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin n), Matrix.toEuclideanLin Nᵀ x ∈ rowSpace M) :
    N * projRow M = N := by
  have ht : projRow M * Nᵀ = Nᵀ := by
    apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
    ext x i
    have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projRow M * Nᵀ) x =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Nᵀ x := by
      rw [map_mul, ContinuousLinearMap.mul_apply, toEuclideanCLM_coe, toEuclideanCLM_coe,
          toEuclideanLin_projRow]
      exact (rowSpace M).starProjection_eq_self_iff.mpr (h x)
    exact congr_fun (congr_arg WithLp.ofLp h1) i
  have := congr_arg Matrix.transpose ht
  simpa [Matrix.transpose_mul, projRow_symm] using this

private lemma projCol_mul_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    projCol M * M = M :=
  projCol_mul_eq_self_of_col fun x => ⟨x, rfl⟩

private lemma self_mul_projRow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M * projRow M = M :=
  mul_projRow_eq_self_of_row fun x => ⟨x, rfl⟩

private lemma projT_add_projTPerp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projT M N + projTPerp M N = N := by
  unfold projT projTPerp
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

private lemma projT_eq_sum {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projT M N = projCol M * N + (1 - projCol M) * N * projRow M := by
  unfold projT
  simp only [Matrix.sub_mul, Matrix.one_mul]
  abel

private lemma projTPerp_projT {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projTPerp M (projT M N) = 0 := by
  have h1 : (1 - projCol M) * projCol M = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, projCol_idemp, sub_self]
  have h2 : projRow M * (1 - projRow M) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, projRow_idemp, sub_self]
  have ht1 : (1 - projCol M) * (projCol M * N) * (1 - projRow M) = 0 := by
    rw [← Matrix.mul_assoc (1 - projCol M) (projCol M) N, h1, Matrix.zero_mul, Matrix.zero_mul]
  have ht2 : (1 - projCol M) * (N * projRow M) * (1 - projRow M) = 0 := by
    calc (1 - projCol M) * (N * projRow M) * (1 - projRow M)
        = (1 - projCol M) * N * (projRow M * (1 - projRow M)) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero]
  have ht3 : (1 - projCol M) * (projCol M * N * projRow M) * (1 - projRow M) = 0 := by
    calc (1 - projCol M) * (projCol M * N * projRow M) * (1 - projRow M)
        = ((1 - projCol M) * projCol M) * N * (projRow M * (1 - projRow M)) := by
            simp [Matrix.mul_assoc]
      _ = 0 := by rw [h1, h2]; simp
  unfold projTPerp projT
  have hdist :
      (1 - projCol M) * (projCol M * N + N * projRow M - projCol M * N * projRow M) * (1 - projRow M) =
      (1 - projCol M) * (projCol M * N) * (1 - projRow M) +
      (1 - projCol M) * (N * projRow M) * (1 - projRow M) -
      (1 - projCol M) * (projCol M * N * projRow M) * (1 - projRow M) := by
    noncomm_ring
  rw [hdist, ht1, ht2, ht3]
  simp

private lemma projT_idemp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projT M (projT M N) = projT M N := by
  have h := projT_add_projTPerp M (projT M N)
  rw [projTPerp_projT, add_zero] at h
  exact h

private lemma projT_mem_tangentSpace {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projT M N ∈ tangentSpace M :=
  projT_idemp M N

private lemma projT_projTPerp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projT M (projTPerp M N) = 0 := by
  have h1 : projCol M * (1 - projCol M) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, projCol_idemp, sub_self]
  have h2 : (1 - projRow M) * projRow M = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, projRow_idemp, sub_self]
  unfold projT projTPerp
  have ha : projCol M * ((1 - projCol M) * N * (1 - projRow M)) = 0 := by
    calc projCol M * ((1 - projCol M) * N * (1 - projRow M))
        = (projCol M * (1 - projCol M)) * N * (1 - projRow M) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have hb : ((1 - projCol M) * N * (1 - projRow M)) * projRow M = 0 := by
    calc ((1 - projCol M) * N * (1 - projRow M)) * projRow M
        = (1 - projCol M) * N * ((1 - projRow M) * projRow M) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [h2]; simp
  rw [ha, hb, zero_add]
  have hc : (0 : Matrix (Fin n) (Fin n) ℝ) * projRow M = 0 := Matrix.zero_mul _
  simp [Matrix.mul_assoc, ha, hc]

private lemma projTPerp_idemp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projTPerp M (projTPerp M N) = projTPerp M N := by
  have h := projT_add_projTPerp M (projTPerp M N)
  rw [projT_projTPerp, zero_add] at h
  exact h

private lemma projT_of_mem_tangentSpace {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : N ∈ tangentSpace M) : projT M N = N := h

private lemma mem_tangentSpace_of_projCol_mul {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : projCol M * N = N) : N ∈ tangentSpace M := by
  show projT M N = N
  unfold projT
  rw [h]
  abel

private lemma mem_tangentSpace_of_mul_projRow {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : N * projRow M = N) : N ∈ tangentSpace M := by
  show projT M N = N
  unfold projT
  rw [h, Matrix.mul_assoc, h]
  abel

private lemma self_mem_tangentSpace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ tangentSpace M :=
  mem_tangentSpace_of_projCol_mul (projCol_mul_self M)

private lemma self_mem_omegaSpace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ omegaSpace M :=
  fun _ _ h => h

private lemma matInner_projTPerp_symm {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projTPerp M A) B = matInner A (projTPerp M B) := by
  unfold projTPerp
  have hL : (1 - projCol M)ᵀ = 1 - projCol M := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, projCol_symm]
  have hR : (1 - projRow M)ᵀ = 1 - projRow M := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, projRow_symm]
  rw [matInner_mul_right_symm hR, matInner_mul_left_symm hL]
  simp [Matrix.mul_assoc]

private lemma matInner_projT_symm {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projT M A) B = matInner A (projT M B) := by
  have hA : projT M A = A - projTPerp M A := eq_sub_of_add_eq (projT_add_projTPerp M A)
  have hB : projT M B = B - projTPerp M B := eq_sub_of_add_eq (projT_add_projTPerp M B)
  rw [hA, hB, matInner_sub_left, matInner_sub_right, matInner_projTPerp_symm]

private lemma matInner_projTPerp_self {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projTPerp M A) (projTPerp M B) = matInner (projTPerp M A) B := by
  rw [matInner_projTPerp_symm, projTPerp_idemp, ← matInner_projTPerp_symm]

private lemma matInner_projT_projTPerp {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projT M A) (projTPerp M B) = 0 := by
  rw [matInner_projT_symm, projT_projTPerp, matInner_zero_right]

private lemma specNorm_projT_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (projT M N) ≤ 2 * specNorm N := by
  rw [projT_eq_sum]
  calc specNorm (projCol M * N + (1 - projCol M) * N * projRow M)
      ≤ specNorm (projCol M * N) + specNorm ((1 - projCol M) * N * projRow M) :=
        specNorm_add_le _ _
    _ ≤ specNorm (projCol M) * specNorm N +
          specNorm (1 - projCol M) * specNorm N * specNorm (projRow M) := by
        refine add_le_add (specNorm_mul_le _ _) ?_
        calc specNorm ((1 - projCol M) * N * projRow M)
            ≤ specNorm ((1 - projCol M) * N) * specNorm (projRow M) := specNorm_mul_le _ _
          _ ≤ (specNorm (1 - projCol M) * specNorm N) * specNorm (projRow M) :=
            mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
    _ ≤ 1 * specNorm N + 1 * specNorm N * 1 := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (specNorm_projCol_le_one M) (specNorm_nonneg N)) ?_
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (specNorm_one_sub_projCol_le_one M) (specNorm_nonneg N))
          (specNorm_projRow_le_one M) (specNorm_nonneg _)
          (mul_nonneg zero_le_one (specNorm_nonneg N))
    _ = 2 * specNorm N := by ring

private lemma specNorm_projTPerp_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (projTPerp M N) ≤ specNorm N := by
  unfold projTPerp
  calc specNorm ((1 - projCol M) * N * (1 - projRow M))
      ≤ specNorm ((1 - projCol M) * N) * specNorm (1 - projRow M) := specNorm_mul_le _ _
    _ ≤ (specNorm (1 - projCol M) * specNorm N) * specNorm (1 - projRow M) :=
        mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
    _ ≤ (1 * specNorm N) * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (specNorm_one_sub_projCol_le_one M) (specNorm_nonneg N))
          (specNorm_one_sub_projRow_le_one M) (specNorm_nonneg _)
          (mul_nonneg zero_le_one (specNorm_nonneg N))
    _ = specNorm N := by ring

-- Omega projection lemmas

private lemma projOmega_mem {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projOmega M N ∈ omegaSpace M := by
  intro i j h
  simp [projOmega, h]

private lemma projOmega_add_comp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projOmega M N + projOmegaComp M N = N := by
  simp [projOmegaComp]

private lemma projOmega_eq_self_of_mem {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : N ∈ omegaSpace M) : projOmega M N = N := by
  ext i j
  by_cases hij : M i j = 0
  · simp [projOmega, hij, h i j hij]
  · simp [projOmega, hij]

private lemma projOmega_projOmegaComp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    projOmega M (projOmegaComp M N) = 0 := by
  ext i j
  by_cases hij : M i j = 0
  · simp [projOmega, hij]
  · simp [projOmega, projOmegaComp, hij]

private lemma entryMaxNorm_projOmega_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    entryMaxNorm (projOmega M N) ≤ entryMaxNorm N := by
  rw [entryMaxNorm_le_iff _ (entryMaxNorm_nonneg N)]
  intro i j
  by_cases hij : M i j = 0
  · simp [projOmega, hij, entryMaxNorm_nonneg N]
  · simp [projOmega, hij, abs_le_entryMaxNorm N i j]

private lemma entryMaxNorm_projOmegaComp_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    entryMaxNorm (projOmegaComp M N) ≤ entryMaxNorm N := by
  rw [entryMaxNorm_le_iff _ (entryMaxNorm_nonneg N)]
  intro i j
  by_cases hij : M i j = 0
  · simp [projOmegaComp, projOmega, hij, abs_le_entryMaxNorm N i j]
  · simp [projOmegaComp, projOmega, hij, entryMaxNorm_nonneg N]

private lemma matInner_projOmega_symm {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projOmega M A) B = matInner A (projOmega M B) := by
  unfold matInner projOmega
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : M i j = 0 <;> simp [hij]

private lemma matInner_projOmegaComp_symm {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projOmegaComp M A) B = matInner A (projOmegaComp M B) := by
  unfold projOmegaComp
  rw [matInner_sub_left, matInner_sub_right, matInner_projOmega_symm]

private lemma matInner_projOmegaComp_self {n : ℕ} (M A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner (projOmegaComp M A) (projOmegaComp M B) = matInner (projOmegaComp M A) B := by
  rw [matInner_projOmegaComp_symm]
  have hid : projOmegaComp M (projOmegaComp M B) = projOmegaComp M B := by
    change projOmegaComp M B - projOmega M (projOmegaComp M B) = projOmegaComp M B
    rw [projOmega_projOmegaComp, sub_zero]
  rw [hid, ← matInner_projOmegaComp_symm]

private lemma signMatrix_mem_omegaSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    signMatrix A ∈ omegaSpace A := by
  intro i j h
  simp [signMatrix, h]

private lemma entryMaxNorm_signMatrix_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    entryMaxNorm (signMatrix A) ≤ 1 := by
  rw [entryMaxNorm_le_iff _ zero_le_one]
  intro i j
  change |if 0 < A i j then (1 : ℝ) else if A i j < 0 then -1 else 0| ≤ 1
  split_ifs <;> norm_num

private lemma entryL1Norm_add_ge_signMatrix {n : ℕ} (As N : Matrix (Fin n) (Fin n) ℝ) :
    entryL1Norm As + matInner (signMatrix As) N + entryL1Norm (projOmegaComp As N) ≤
      entryL1Norm (As + N) := by
  have hpt : ∀ i j : Fin n,
      |As i j| + signMatrix As i j * N i j + |projOmegaComp As N i j| ≤ |As i j + N i j| := by
    intro i j
    by_cases hpos : 0 < As i j
    · have hne : As i j ≠ 0 := ne_of_gt hpos
      have hs : signMatrix As i j = 1 := by simp [signMatrix, hpos]
      have hc : projOmegaComp As N i j = 0 := by simp [projOmegaComp, projOmega, hne]
      rw [hs, hc, one_mul, abs_zero, add_zero, abs_of_pos hpos]
      exact le_abs_self _
    · by_cases hneg : As i j < 0
      · have hne : As i j ≠ 0 := ne_of_lt hneg
        have hs : signMatrix As i j = -1 := by simp [signMatrix, hpos, hneg]
        have hc : projOmegaComp As N i j = 0 := by simp [projOmegaComp, projOmega, hne]
        rw [hs, hc, neg_one_mul, abs_zero, add_zero, abs_of_neg hneg]
        have := neg_le_abs (As i j + N i j)
        linarith
      · have hz : As i j = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
        have hs : signMatrix As i j = 0 := by simp [signMatrix, hz]
        have hc : projOmegaComp As N i j = N i j := by simp [projOmegaComp, projOmega, hz]
        rw [hs, hc, hz]
        simp
  unfold entryL1Norm matInner
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, |As i j|) +
        (∑ i : Fin n, ∑ j : Fin n, signMatrix As i j * N i j) +
        (∑ i : Fin n, ∑ j : Fin n, |projOmegaComp As N i j|) =
      ∑ i : Fin n, ∑ j : Fin n,
        (|As i j| + signMatrix As i j * N i j + |projOmegaComp As N i j|) := by
    simp_rw [Finset.sum_add_distrib]
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j

-- Properties of mu and xi

private lemma mu_bddAbove {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ N ∈ omegaSpace M, entryMaxNorm N ≤ 1 ∧ r = specNorm N} := by
  refine ⟨(n : ℝ), ?_⟩
  rintro r ⟨N, _, hN, rfl⟩
  calc specNorm N ≤ (n : ℝ) * entryMaxNorm N := specNorm_le_nat_mul_entryMaxNorm N
    _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg n)
    _ = (n : ℝ) := mul_one _

private lemma mu_nonempty {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    {r : ℝ | ∃ N ∈ omegaSpace M, entryMaxNorm N ≤ 1 ∧ r = specNorm N}.Nonempty :=
  ⟨0, 0, (omegaSpace M).zero_mem, by simp [entryMaxNorm_zero], specNorm_zero.symm⟩

private lemma le_mu {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N ∈ omegaSpace M) (hb : entryMaxNorm N ≤ 1) :
    specNorm N ≤ mu M :=
  le_csSup (mu_bddAbove M) ⟨N, hN, hb, rfl⟩

private lemma mu_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ mu M := by
  have h := le_mu (M := M) (omegaSpace M).zero_mem (by simp [entryMaxNorm_zero])
  rwa [specNorm_zero] at h

private lemma specNorm_le_mu_mul_entryMaxNorm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N ∈ omegaSpace M) : specNorm N ≤ mu M * entryMaxNorm N := by
  by_cases h0 : entryMaxNorm N = 0
  · have hNz : N = 0 := (entryMaxNorm_eq_zero_iff N).mp h0
    simp [hNz, specNorm_zero, entryMaxNorm_zero]
  · have hpos : 0 < entryMaxNorm N := lt_of_le_of_ne (entryMaxNorm_nonneg N) (Ne.symm h0)
    have hmem : (entryMaxNorm N)⁻¹ • N ∈ omegaSpace M := (omegaSpace M).smul_mem _ hN
    have hbd : entryMaxNorm ((entryMaxNorm N)⁻¹ • N) ≤ 1 := by
      rw [entryMaxNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
    have hle := le_mu hmem hbd
    rw [specNorm_smul, abs_of_pos (inv_pos.mpr hpos)] at hle
    rwa [inv_mul_le_iff₀ hpos, mul_comm] at hle

private lemma mu_pos_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ≠ 0) :
    0 < mu M := by
  have hex : ∃ i j : Fin n, M i j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hM
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hex
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i' j' => if i' = i ∧ j' = j then 1 else 0
  have hEmem : E ∈ omegaSpace M := by
    intro i' j' h0
    have hne : ¬(i' = i ∧ j' = j) := fun ⟨a, b⟩ => hij (by subst a; subst b; exact h0)
    simp [E, hne]
  have hEmax : entryMaxNorm E ≤ 1 := by
    rw [entryMaxNorm_le_iff _ zero_le_one]
    intro i' j'
    simp only [E, Matrix.of_apply]
    split_ifs <;> norm_num
  have hEspec : 1 ≤ specNorm E := by
    have := abs_apply_le_specNorm E i j
    simpa [E] using this
  linarith [le_mu hEmem hEmax]

private lemma xi_bddAbove {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ N ∈ tangentSpace M, specNorm N ≤ 1 ∧ r = entryMaxNorm N} := by
  refine ⟨1, ?_⟩
  rintro r ⟨N, _, hN, rfl⟩
  exact (entryMaxNorm_le_specNorm N).trans hN

private lemma xi_nonempty {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    {r : ℝ | ∃ N ∈ tangentSpace M, specNorm N ≤ 1 ∧ r = entryMaxNorm N}.Nonempty :=
  ⟨0, 0, (tangentSpace M).zero_mem, by simp [specNorm_zero], entryMaxNorm_zero.symm⟩

private lemma le_xi {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N ∈ tangentSpace M) (hb : specNorm N ≤ 1) :
    entryMaxNorm N ≤ xi M :=
  le_csSup (xi_bddAbove M) ⟨N, hN, hb, rfl⟩

private lemma xi_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ xi M := by
  have h := le_xi (M := M) (tangentSpace M).zero_mem (by simp [specNorm_zero])
  rwa [entryMaxNorm_zero] at h

private lemma entryMaxNorm_le_xi_mul_specNorm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N ∈ tangentSpace M) : entryMaxNorm N ≤ xi M * specNorm N := by
  by_cases h0 : specNorm N = 0
  · have hNz : N = 0 := (specNorm_eq_zero_iff N).mp h0
    simp [hNz, specNorm_zero, entryMaxNorm_zero]
  · have hpos : 0 < specNorm N := lt_of_le_of_ne (specNorm_nonneg N) (Ne.symm h0)
    have hmem : (specNorm N)⁻¹ • N ∈ tangentSpace M := (tangentSpace M).smul_mem _ hN
    have hbd : specNorm ((specNorm N)⁻¹ • N) ≤ 1 := by
      rw [specNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
    have hle := le_xi hmem hbd
    rw [entryMaxNorm_smul, abs_of_pos (inv_pos.mpr hpos)] at hle
    rwa [inv_mul_le_iff₀ hpos, mul_comm] at hle

private lemma xi_pos_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ≠ 0) :
    0 < xi M := by
  have h1 : 0 < specNorm M := lt_of_le_of_ne (specNorm_nonneg M) (fun h => hM ((specNorm_eq_zero_iff M).mp h.symm))
  have h2 : 0 < entryMaxNorm M := lt_of_le_of_ne (entryMaxNorm_nonneg M) (fun h => hM ((entryMaxNorm_eq_zero_iff M).mp h.symm))
  have hle := entryMaxNorm_le_xi_mul_specNorm (self_mem_tangentSpace M)
  by_contra h
  push_neg at h
  have : xi M * specNorm M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h1.le
  linarith

-- Canonical polar factor and nuclear-norm duality via Mathlib singular values

private noncomputable def polarCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let T := Matrix.toEuclideanLin M
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  ∑ i : Fin n,
    InnerProductSpace.rankOne ℝ
      (if T.singularValues i = 0 then (0 : EuclideanSpace ℝ (Fin n))
       else (T.singularValues i)⁻¹ • T (b i))
      (b i)

private noncomputable def polarFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (polarCLM M)

private lemma toEuclideanLin_polarFactor_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    let T := Matrix.toEuclideanLin M
    let hT := T.isSymmetric_adjoint_comp_self
    let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
    Matrix.toEuclideanLin (polarFactor M) x =
      ∑ i : Fin n, ⟪b i, x⟫ •
        (if T.singularValues i = 0 then (0 : EuclideanSpace ℝ (Fin n))
         else (T.singularValues i)⁻¹ • T (b i)) := by
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (polarFactor M) x = _
  simp [polarFactor, polarCLM, ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply]

private lemma svd_inner_T_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    let T := Matrix.toEuclideanLin M
    let hT := T.isSymmetric_adjoint_comp_self
    let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
    ⟪T (b i), T (b j)⟫ = if i = j then (T.singularValues i) ^ 2 else 0 := by
  intro T hT b
  calc ⟪T (b i), T (b j)⟫
      = ⟪b i, (T.adjoint ∘ₗ T) (b j)⟫ := by
          rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    _ = ⟪b i, (hT.eigenvalues finrank_euclideanSpace_fin j : ℝ) • b j⟫ := by
          congr 1
          exact hT.apply_eigenvectorBasis finrank_euclideanSpace_fin j
    _ = (hT.eigenvalues finrank_euclideanSpace_fin j) * ⟪b i, b j⟫ := by
          rw [inner_smul_right]
    _ = if i = j then (T.singularValues i) ^ 2 else 0 := by
          rw [onb_inner_eq_ite b]
          split_ifs with h
          · subst h
            rw [mul_one, ← T.sq_singularValues_fin finrank_euclideanSpace_fin i]
          · rw [mul_zero]

private lemma svd_norm_T_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    let T := Matrix.toEuclideanLin M
    let hT := T.isSymmetric_adjoint_comp_self
    let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
    ‖T (b i)‖ = T.singularValues i := by
  intro T hT b
  have hsq : ‖T (b i)‖ ^ 2 = (T.singularValues i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, svd_inner_T_eq M i i, if_pos rfl]
  exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp hsq

private lemma svd_T_eq_zero_of_sv_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (h : (Matrix.toEuclideanLin M).singularValues i = 0) :
    Matrix.toEuclideanLin M
      ((Matrix.toEuclideanLin M).isSymmetric_adjoint_comp_self.eigenvectorBasis
        finrank_euclideanSpace_fin i) = 0 := by
  have hn : ‖Matrix.toEuclideanLin M
      ((Matrix.toEuclideanLin M).isSymmetric_adjoint_comp_self.eigenvectorBasis
        finrank_euclideanSpace_fin i)‖ = 0 := by
    rw [svd_norm_T_eq, h]
  exact norm_eq_zero.mp hn

private lemma polarFactor_apply_mem_colSpace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (polarFactor M) x ∈ colSpace M := by
  rw [toEuclideanLin_polarFactor_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  split_ifs
  · exact (colSpace M).zero_mem
  · exact Submodule.smul_mem _ _ ⟨_, rfl⟩

private lemma projCol_mul_polarFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    projCol M * polarFactor M = polarFactor M :=
  projCol_mul_eq_self_of_col (polarFactor_apply_mem_colSpace M)

private lemma polarFactor_apply_eq_zero_of_ker {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Matrix.toEuclideanLin M x = 0) :
    Matrix.toEuclideanLin (polarFactor M) x = 0 := by
  let T := Matrix.toEuclideanLin M
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  rw [toEuclideanLin_polarFactor_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h0
  · simp
  · have hinner : ⟪b i, x⟫ = 0 := by
      have h1 : ⟪T (b i), T x⟫ = 0 := by rw [hx, inner_zero_right]
      have h2 : ⟪T (b i), T x⟫ = (T.singularValues i) ^ 2 * ⟪b i, x⟫ := by
        calc ⟪T (b i), T x⟫
            = ⟪(T.adjoint ∘ₗ T) (b i), x⟫ := by
                rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
          _ = ⟪hT.eigenvalues finrank_euclideanSpace_fin i • b i, x⟫ := by
                congr 1
                exact hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
          _ = hT.eigenvalues finrank_euclideanSpace_fin i * ⟪b i, x⟫ := by
                rw [inner_smul_left, conj_trivial]
          _ = (T.singularValues i) ^ 2 * ⟪b i, x⟫ := by
                rw [← T.sq_singularValues_fin finrank_euclideanSpace_fin i]
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 h0)
    exact smul_eq_zero_of_left hinner _

private lemma norm_polarFactor_apply_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (polarFactor M) x‖ ≤ ‖x‖ := by
  let T := Matrix.toEuclideanLin M
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    if T.singularValues i = 0 then 0 else (T.singularValues i)⁻¹ • T (b i)
  have hu : ∀ i j : Fin n, ⟪u i, u j⟫ = if i = j then (if T.singularValues i = 0 then 0 else 1) else 0 := by
    intro i j
    dsimp [u]
    by_cases hi : T.singularValues i = 0
    · simp [hi]
    · by_cases hj : T.singularValues j = 0
      · have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp [hi, hj, hne]
      · simp only [hi, hj, ↓reduceIte, inner_smul_left, inner_smul_right, conj_trivial]
        rw [svd_inner_T_eq M i j]
        split_ifs with hij
        · subst hij
          dsimp only [T] at hi ⊢
          have hinv : ∀ a : ℝ, a ≠ 0 → a⁻¹ * (a⁻¹ * (a * a)) = 1 := fun a ha => by field_simp [ha]
          convert hinv _ hi using 1 <;> first | rfl | ring
        · ring
  have hsq : ‖Matrix.toEuclideanLin (polarFactor M) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [toEuclideanLin_polarFactor_apply, ← real_inner_self_eq_norm_sq, sum_inner]
    calc ∑ i : Fin n, ⟪⟪b i, x⟫ • u i, ∑ j : Fin n, ⟪b j, x⟫ • u j⟫
        = ∑ i : Fin n, ∑ j : Fin n, ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪u i, u j⟫ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_smul_left, inner_smul_right, conj_trivial]
            ring
      _ = ∑ i : Fin n, ⟪b i, x⟫ ^ 2 * (if T.singularValues i = 0 then 0 else 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [hu]
            simp [sq]
      _ ≤ ∑ i : Fin n, ⟪b i, x⟫ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs <;> nlinarith [sq_nonneg ⟪b i, x⟫]
      _ = ‖x‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right x
  exact le_of_sq_le_sq hsq (norm_nonneg x)

private lemma specNorm_polarFactor_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (polarFactor M) ≤ 1 :=
  specNorm_le_bound _ zero_le_one fun x => by simpa using norm_polarFactor_apply_le M x

private lemma matInner_polarFactor_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matInner (polarFactor M) M = nuclearNorm M := by
  let T := Matrix.toEuclideanLin M
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  rw [matInner_eq_sum_inner_onb b]
  unfold nuclearNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_polarFactor_apply]
  have hpick :
      (∑ j : Fin n, ⟪b j, b i⟫ •
        (if T.singularValues j = 0 then (0 : EuclideanSpace ℝ (Fin n))
         else (T.singularValues j)⁻¹ • T (b j))) =
      (if T.singularValues i = 0 then (0 : EuclideanSpace ℝ (Fin n))
       else (T.singularValues i)⁻¹ • T (b i)) := by
    rw [Finset.sum_eq_single i]
    · rw [onb_inner_eq_ite b i i, if_pos rfl, one_smul]
    · intro j _ hne
      rw [onb_inner_eq_ite b j i, if_neg hne, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hpick]
  split_ifs with h0
  · rw [h0, inner_zero_left]
  · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, svd_norm_T_eq M i,
        sq, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

private lemma nuclearNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ nuclearNorm M :=
  Finset.sum_nonneg fun i _ => (Matrix.toEuclideanLin M).singularValues_nonneg i

private lemma nuclearNorm_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm M = 0 ↔ M = 0 := by
  constructor
  · intro h
    unfold nuclearNorm at h
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), (Matrix.toEuclideanLin M).singularValues i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun (j : Fin n) _ => (Matrix.toEuclideanLin M).singularValues_nonneg j)).mp h
    have hsv : (Matrix.toEuclideanLin M).singularValues = 0 := by
      ext k
      by_cases hk : k < n
      · exact hi ⟨k, hk⟩ (Finset.mem_univ _)
      · exact (Matrix.toEuclideanLin M).singularValues_of_finrank_le (by simpa [finrank_euclideanSpace_fin] using le_of_not_gt hk)
    have hT0 : Matrix.toEuclideanLin M = 0 :=
      (Matrix.toEuclideanLin M).singularValues_eq_zero_iff.mp hsv
    exact Matrix.toEuclideanLin.injective (by simpa using hT0)
  · rintro rfl
    simp [nuclearNorm]

private lemma nuclearNorm_pos_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ≠ 0) :
    0 < nuclearNorm M :=
  lt_of_le_of_ne (nuclearNorm_nonneg M) (fun h => hM ((nuclearNorm_eq_zero_iff M).mp h.symm))

private lemma abs_matInner_le_specNorm_mul_nuclearNorm {n : ℕ}
    (Y M : Matrix (Fin n) (Fin n) ℝ) :
    |matInner Y M| ≤ specNorm Y * nuclearNorm M := by
  let T := Matrix.toEuclideanLin M
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  rw [matInner_eq_sum_inner_onb b]
  unfold nuclearNorm
  calc |∑ i : Fin n, ⟪Matrix.toEuclideanLin Y (b i), T (b i)⟫|
      ≤ ∑ i : Fin n, |⟪Matrix.toEuclideanLin Y (b i), T (b i)⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ‖Matrix.toEuclideanLin Y (b i)‖ * ‖T (b i)‖ :=
        Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ ∑ i : Fin n, (specNorm Y * ‖b i‖) * T.singularValues i :=
        Finset.sum_le_sum fun i _ => by
          rw [svd_norm_T_eq]
          exact mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le Y (b i)) (T.singularValues_nonneg i)
    _ = specNorm Y * ∑ i : Fin n, T.singularValues i := by
        simp_rw [b.orthonormal.1, mul_one, ← Finset.mul_sum]

private lemma polarFactor_eq_of_thin_svd {n k : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {U V : Matrix (Fin n) (Fin k) ℝ} {σ : Fin k → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ j, 0 < σ j)
    (hB : B = U * Matrix.diagonal σ * Vᵀ) :
    polarFactor B = U * Vᵀ := by
  let T := Matrix.toEuclideanLin B
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  apply Matrix.toEuclideanLin.injective
  apply b.toBasis.ext
  intro i
  change Matrix.toEuclideanLin (polarFactor B) (b i) = Matrix.toEuclideanLin (U * Vᵀ) (b i)
  rw [toEuclideanLin_polarFactor_apply]
  have hpick :
      (∑ j : Fin n, ⟪b j, b i⟫ •
        (if T.singularValues j = 0 then (0 : EuclideanSpace ℝ (Fin n))
         else (T.singularValues j)⁻¹ • T (b j))) =
      (if T.singularValues i = 0 then (0 : EuclideanSpace ℝ (Fin n))
       else (T.singularValues i)⁻¹ • T (b i)) := by
    rw [Finset.sum_eq_single i]
    · rw [onb_inner_eq_ite b i i, if_pos rfl, one_smul]
    · intro j _ hne
      rw [onb_inner_eq_ite b j i, if_neg hne, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hpick]
  let w : Fin k → ℝ := Vᵀ *ᵥ (b i).ofLp
  have hBv : B *ᵥ (b i).ofLp = U *ᵥ (fun j => σ j * w j) := by
    rw [hB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    ext j
    simp [Matrix.mulVec_diagonal, w]
  have hBtB : Bᵀ * B = V * Matrix.diagonal (fun j => σ j ^ 2) * Vᵀ := by
    rw [hB]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc (V * (Matrix.diagonal σ * Uᵀ)) * (U * Matrix.diagonal σ * Vᵀ)
        = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun j => σ j ^ 2) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd : (fun j => σ j * σ j) = (fun j => σ j ^ 2) := by
            ext j; exact (sq (σ j)).symm
          rw [hd]
  have heig : (Bᵀ * B) *ᵥ (b i).ofLp = (T.singularValues i) ^ 2 • (b i).ofLp := by
    have h1 : (T.adjoint ∘ₗ T) (b i) = (T.singularValues i) ^ 2 • b i := by
      have ha := hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
      rw [← T.sq_singularValues_fin finrank_euclideanSpace_fin i] at ha
      exact ha
    have h2 : Matrix.toEuclideanLin (Bᵀ * B) = T.adjoint ∘ₗ T := by
      have hadj : Matrix.toEuclideanLin Bᵀ = T.adjoint := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
      rw [← hadj]
      ext x j
      simp [T, toEuclideanLin_ofLp_eq, Matrix.mulVec_mulVec]
    have h1' : Matrix.toEuclideanLin (Bᵀ * B) (b i) = (T.singularValues i) ^ 2 • b i := by
      rw [h2]; exact h1
    exact congr_arg WithLp.ofLp h1'
  have hw_eig : ∀ j : Fin k, (σ j ^ 2 - T.singularValues i ^ 2) * w j = 0 := by
    have h1 := congr_arg (Vᵀ *ᵥ ·) heig
    rw [hBtB, Matrix.mulVec_mulVec] at h1
    have hassoc : Vᵀ * (V * Matrix.diagonal (fun j => σ j ^ 2) * Vᵀ) =
        Matrix.diagonal (fun j => σ j ^ 2) * Vᵀ := by
      calc Vᵀ * (V * Matrix.diagonal (fun j => σ j ^ 2) * Vᵀ)
          = (Vᵀ * V) * Matrix.diagonal (fun j => σ j ^ 2) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => σ j ^ 2) * Vᵀ := by rw [hV, Matrix.one_mul]
    rw [hassoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
    intro j
    have hj := congr_fun h1 j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
    change σ j ^ 2 * w j = T.singularValues i ^ 2 * w j at hj
    linarith
  split_ifs with h0
  · have hw0 : w = 0 := by
      ext j
      have hj := hw_eig j
      rw [h0] at hj
      simp at hj
      exact hj.resolve_left (ne_of_gt (hσ j))
    ext r
    simp [toEuclideanLin_ofLp_eq, ← Matrix.mulVec_mulVec, w, hw0]
  · have hsv_pos : 0 < T.singularValues i :=
      lt_of_le_of_ne (T.singularValues_nonneg i) (Ne.symm h0)
    have hsw : ∀ j : Fin k, σ j * w j = T.singularValues i * w j := by
      intro j
      have hj := hw_eig j
      have hfac : (σ j - T.singularValues i) * (σ j + T.singularValues i) * w j = 0 := by
        linarith
      have hsum_pos : 0 < σ j + T.singularValues i := add_pos (hσ j) hsv_pos
      rcases mul_eq_zero.mp hfac with h1 | hwj
      · have hdiff : σ j - T.singularValues i = 0 :=
          (mul_eq_zero.mp h1).resolve_right (ne_of_gt hsum_pos)
        rw [sub_eq_zero.mp hdiff]
      · simp [hwj]
    ext r
    have hTbi : (T (b i)).ofLp = B *ᵥ (b i).ofLp := rfl
    change (T.singularValues i)⁻¹ * (T (b i)).ofLp r = ((U * Vᵀ) *ᵥ (b i).ofLp) r
    rw [hTbi, hBv, ← Matrix.mulVec_mulVec]
    have heq_vec : (fun j => σ j * w j) = T.singularValues i • w := by
      ext j
      simpa [Pi.smul_apply, smul_eq_mul] using hsw j
    rw [heq_vec, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, w]
    field_simp [h0]

private lemma mem_rowSpace_orth_iff_toEuclideanLin_eq_zero {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (rowSpace B)ᗮ ↔ Matrix.toEuclideanLin B x = 0 := by
  constructor
  · intro hx
    apply ext_inner_left ℝ
    intro y
    rw [inner_zero_right]
    have h1 : ⟪y, Matrix.toEuclideanLin B x⟫ = ⟪Matrix.toEuclideanLin Bᵀ y, x⟫ := by
      have hadj : Matrix.toEuclideanLin Bᵀ = (Matrix.toEuclideanLin B).adjoint := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
      rw [hadj, LinearMap.adjoint_inner_left]
    rw [h1]
    have hy : Matrix.toEuclideanLin Bᵀ y ∈ rowSpace B := ⟨y, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal hy hx
  · intro hx y hy
    rcases hy with ⟨z, rfl⟩
    have hadj : Matrix.toEuclideanLin Bᵀ = (Matrix.toEuclideanLin B).adjoint := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
    rw [hadj, LinearMap.adjoint_inner_left, hx, inner_zero_right]

private lemma projTPerp_apply_mem_colSpace_orth {n : ℕ}
    (B N : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (projTPerp B N) x ∈ (colSpace B)ᗮ := by
  unfold projTPerp
  rw [show ((1 - projCol B) * N * (1 - projRow B)) = (1 - projCol B) * (N * (1 - projRow B)) from
        Matrix.mul_assoc _ _ _]
  have h2 : Matrix.toEuclideanLin ((1 - projCol B) * (N * (1 - projRow B))) x =
      (colSpace B)ᗮ.starProjection (Matrix.toEuclideanLin (N * (1 - projRow B)) x) := by
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((1 - projCol B) * (N * (1 - projRow B))) x = _
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        map_sub, map_one, projCol]
    simp [Submodule.starProjection_orthogonal]
    rfl
  rw [h2]
  exact (colSpace B)ᗮ.starProjection_apply_mem _

private lemma projTPerp_apply_eq_zero_of_mem_rowSpace {n : ℕ}
    (B N : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rowSpace B) :
    Matrix.toEuclideanLin (projTPerp B N) x = 0 := by
  unfold projTPerp
  have h1 : Matrix.toEuclideanLin (1 - projRow B) x = 0 := by
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - projRow B) x = 0
    simp [map_sub, map_one, projRow, (rowSpace B).starProjection_eq_self_iff.mpr hx]
  calc Matrix.toEuclideanLin ((1 - projCol B) * N * (1 - projRow B)) x
      = Matrix.toEuclideanLin ((1 - projCol B) * N) (Matrix.toEuclideanLin (1 - projRow B) x) := by
          change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (((1 - projCol B) * N) * (1 - projRow B)) x = _
          rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; rfl
    _ = 0 := by rw [h1, map_zero]

private lemma polarFactor_projTPerp_mem_colSpace_orth {n : ℕ}
    (B N : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (polarFactor (projTPerp B N)) x ∈ (colSpace B)ᗮ := by
  have hsub : colSpace (projTPerp B N) ≤ (colSpace B)ᗮ := by
    rintro y ⟨z, rfl⟩
    exact projTPerp_apply_mem_colSpace_orth B N z
  exact hsub (polarFactor_apply_mem_colSpace (projTPerp B N) x)

private lemma specNorm_polarFactor_add_projTPerp_le_one {n : ℕ}
    (B N : Matrix (Fin n) (Fin n) ℝ) :
    specNorm (polarFactor B + polarFactor (projTPerp B N)) ≤ 1 := by
  refine specNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  let x1 := (rowSpace B).starProjection x
  let x2 := (rowSpace B)ᗮ.starProjection x
  have hdecomp : x = x1 + x2 := (Submodule.starProjection_add_starProjection_orthogonal (K := rowSpace B) x).symm
  have hker1 : Matrix.toEuclideanLin (polarFactor B) x2 = 0 :=
    polarFactor_apply_eq_zero_of_ker B
      ((mem_rowSpace_orth_iff_toEuclideanLin_eq_zero B x2).mp ((rowSpace B)ᗮ.starProjection_apply_mem x))
  have hker2 : Matrix.toEuclideanLin (polarFactor (projTPerp B N)) x1 = 0 :=
    polarFactor_apply_eq_zero_of_ker (projTPerp B N)
      (projTPerp_apply_eq_zero_of_mem_rowSpace B N ((rowSpace B).starProjection_apply_mem x))
  have hWx : Matrix.toEuclideanLin (polarFactor B + polarFactor (projTPerp B N)) x =
      Matrix.toEuclideanLin (polarFactor B) x1 +
        Matrix.toEuclideanLin (polarFactor (projTPerp B N)) x2 := by
    have hadd : Matrix.toEuclideanLin (polarFactor B + polarFactor (projTPerp B N)) x =
        Matrix.toEuclideanLin (polarFactor B) x +
          Matrix.toEuclideanLin (polarFactor (projTPerp B N)) x := by
      simp [map_add]
    rw [hadd]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add, hker1, hker2, add_zero, zero_add]
  have horth_out :
      ⟪Matrix.toEuclideanLin (polarFactor B) x1,
       Matrix.toEuclideanLin (polarFactor (projTPerp B N)) x2⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (polarFactor_apply_mem_colSpace B x1)
      (polarFactor_projTPerp_mem_colSpace_orth B N x2)
  have horth_in : ⟪x1, x2⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      ((rowSpace B).starProjection_apply_mem x)
      ((rowSpace B)ᗮ.starProjection_apply_mem x)
  have hsq : ‖Matrix.toEuclideanLin (polarFactor B + polarFactor (projTPerp B N)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hWx, norm_add_sq_real, horth_out, mul_zero, add_zero]
    rw [hdecomp, norm_add_sq_real, horth_in, mul_zero, add_zero]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (norm_polarFactor_apply_le B x1) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_polarFactor_apply_le (projTPerp B N) x2) 2)
  exact le_of_sq_le_sq hsq (norm_nonneg x)

private lemma matInner_polarFactor_projTPerp_left {n : ℕ}
    (B N : Matrix (Fin n) (Fin n) ℝ) :
    matInner (polarFactor (projTPerp B N)) B = 0 := by
  rw [matInner_eq_sum_inner_onb (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcol_mem : Matrix.toEuclideanLin B (EuclideanSpace.basisFun (Fin n) ℝ i) ∈ colSpace B :=
    ⟨EuclideanSpace.basisFun (Fin n) ℝ i, rfl⟩
  exact Submodule.inner_left_of_mem_orthogonal hcol_mem
    (polarFactor_projTPerp_mem_colSpace_orth B N _)

private lemma matInner_polarFactor_projTPerp_eq_nuclearNorm {n : ℕ}
    (B N : Matrix (Fin n) (Fin n) ℝ) :
    matInner (polarFactor (projTPerp B N)) N = nuclearNorm (projTPerp B N) := by
  let P := polarFactor (projTPerp B N)
  have hmem : P = projTPerp B P := by
    have hl : (1 - projCol B) * P = P := by
      apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
      ext x i
      have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((1 - projCol B) * P) x =
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P x := by
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            map_sub, map_one, projCol]
        have horth : (1 - (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
            ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (colSpace B).starProjection))
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P x) =
            (colSpace B)ᗮ.starProjection (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P x) := by
          simp [Submodule.starProjection_orthogonal]
        rw [horth]
        exact (colSpace B)ᗮ.starProjection_eq_self_iff.mpr
          (polarFactor_projTPerp_mem_colSpace_orth B N x)
      exact congr_fun (congr_arg WithLp.ofLp h1) i
    have hr : P * (1 - projRow B) = P := by
      apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
      ext x i
      have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P * (1 - projRow B)) x =
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P x := by
        have hdecomp : x = (rowSpace B).starProjection x + (rowSpace B)ᗮ.starProjection x :=
          (Submodule.starProjection_add_starProjection_orthogonal (K := rowSpace B) x).symm
        have hproj : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - projRow B) x =
            (rowSpace B)ᗮ.starProjection x := by
          simp [map_sub, map_one, projRow, Submodule.starProjection_orthogonal]
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hproj]
        change Matrix.toEuclideanLin P ((rowSpace B)ᗮ.starProjection x) =
          Matrix.toEuclideanLin P x
        conv_rhs => rw [hdecomp]
        rw [map_add,
          polarFactor_apply_eq_zero_of_ker (projTPerp B N)
            (projTPerp_apply_eq_zero_of_mem_rowSpace B N ((rowSpace B).starProjection_apply_mem x)),
          zero_add]
      exact congr_fun (congr_arg WithLp.ofLp h1) i
    show P = (1 - projCol B) * P * (1 - projRow B)
    rw [hl, hr]
  calc matInner P N
      = matInner (projTPerp B P) N := by rw [← hmem]
    _ = matInner P (projTPerp B N) := matInner_projTPerp_symm B P N
    _ = nuclearNorm (projTPerp B N) := matInner_polarFactor_self (projTPerp B N)

-- Formalized theorems and complete proofs

/-- Proposition 1 (prop:trans): If mu(A*) * xi(B*) < 1 then Omega(A*) ∩ T(B*) = {0}. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (As Bs : Matrix (Fin n) (Fin n) ℝ),
    mu As * xi Bs < 1 → omegaSpace As ⊓ tangentSpace Bs = ⊥

theorem prove_claim_1 : claim_1 := by
  intro n As Bs hlt
  rw [Submodule.eq_bot_iff]
  intro N ⟨hΩ, hT⟩
  by_contra hN
  have hpos : 0 < specNorm N :=
    lt_of_le_of_ne (specNorm_nonneg N) (fun h => hN ((specNorm_eq_zero_iff N).mp h.symm))
  have h1 : specNorm N ≤ mu As * entryMaxNorm N := specNorm_le_mu_mul_entryMaxNorm hΩ
  have h2 : entryMaxNorm N ≤ xi Bs * specNorm N := entryMaxNorm_le_xi_mul_specNorm hT
  have h3 : specNorm N ≤ (mu As * xi Bs) * specNorm N := by
    calc specNorm N ≤ mu As * entryMaxNorm N := h1
      _ ≤ mu As * (xi Bs * specNorm N) := mul_le_mul_of_nonneg_left h2 (mu_nonneg As)
      _ = (mu As * xi Bs) * specNorm N := by ring
  nlinarith

/-- Theorem 1 (theo:unp): Rank-sparsity uncertainty principle xi(M) * mu(M) ≥ 1 for M ≠ 0. -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    M ≠ 0 → 1 ≤ xi M * mu M

theorem prove_claim_2 : claim_2 := by
  intro n M hM
  by_contra hlt
  push_neg at hlt
  have hlt' : mu M * xi M < 1 := by rwa [mul_comm]
  have hbot : omegaSpace M ⊓ tangentSpace M = ⊥ := prove_claim_1 n M M hlt'
  have hmem : M ∈ omegaSpace M ⊓ tangentSpace M := ⟨self_mem_omegaSpace M, self_mem_tangentSpace M⟩
  rw [hbot] at hmem
  exact hM hmem

/-- Proposition 2 (prop:sc): Dual-certificate sufficient conditions for unique SDP recovery. -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (As Bs : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (k : ℕ) (U V : Matrix (Fin n) (Fin k) ℝ) (σ : Fin k → ℝ),
    Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ i, 0 < σ i) → Bs = U * Matrix.diagonal σ * Vᵀ →
    omegaSpace As ⊓ tangentSpace Bs = ⊥ →
    (∃ Q : Matrix (Fin n) (Fin n) ℝ,
      projT Bs Q = U * Vᵀ ∧
      projOmega As Q = γ • signMatrix As ∧
      specNorm (projTPerp Bs Q) < 1 ∧
      entryMaxNorm (projOmegaComp As Q) < γ) →
    IsUniqueSDPMin (As + Bs) γ As Bs

theorem prove_claim_3 : claim_3 := by
  intro n As Bs γ k U V σ hU hV hσ hB htrans ⟨Q, hPTQ, hPΩQ, hPerpQ, hCompQ⟩
  refine ⟨rfl, ?_⟩
  intro A B hAB hne
  let NA := A - As
  let NB := B - Bs
  have hA : A = As + NA := by simp [NA]
  have hB' : B = Bs + NB := by simp [NB]
  have hsum : NA + NB = 0 := by
    have : A + B - (As + Bs) = 0 := by rw [hAB, sub_self]
    calc NA + NB = A + B - (As + Bs) := by simp [NA, NB]; abel
      _ = 0 := this
  have hγpos : 0 < γ := lt_of_le_of_lt (entryMaxNorm_nonneg _) hCompQ
  have hpol : polarFactor Bs = U * Vᵀ := polarFactor_eq_of_thin_svd hU hV hσ hB
  -- Lower bound on gamma * ||As + NA||_1
  have hl1_lb :
      γ * entryL1Norm As + matInner Q NA +
        (γ - entryMaxNorm (projOmegaComp As Q)) * entryL1Norm (projOmegaComp As NA) ≤
      γ * entryL1Norm A := by
    rw [hA]
    have h1 := mul_le_mul_of_nonneg_left (entryL1Norm_add_ge_signMatrix As NA) hγpos.le
    have h2 : matInner (γ • signMatrix As) NA =
        matInner Q NA - matInner (projOmegaComp As Q) (projOmegaComp As NA) := by
      rw [← hPΩQ]
      have hdecomp : projOmega As Q = Q - projOmegaComp As Q :=
        eq_sub_of_add_eq (projOmega_add_comp As Q)
      rw [hdecomp, matInner_sub_left, matInner_projOmegaComp_self]
    have h3 : matInner (projOmegaComp As Q) (projOmegaComp As NA) ≤
        entryMaxNorm (projOmegaComp As Q) * entryL1Norm (projOmegaComp As NA) :=
      (le_abs_self _).trans (abs_matInner_le_entryMaxNorm_mul_entryL1Norm _ _)
    rw [matInner_smul_left] at h2
    linarith
  -- Lower bound on ||Bs + NB||_*
  have hnuc_lb :
      nuclearNorm Bs + matInner Q NB +
        (1 - specNorm (projTPerp Bs Q)) * nuclearNorm (projTPerp Bs NB) ≤
      nuclearNorm B := by
    rw [hB']
    let W := polarFactor Bs + polarFactor (projTPerp Bs NB)
    have hWspec : specNorm W ≤ 1 := specNorm_polarFactor_add_projTPerp_le_one Bs NB
    have hdual : matInner W (Bs + NB) ≤ nuclearNorm (Bs + NB) := by
      calc matInner W (Bs + NB)
          ≤ |matInner W (Bs + NB)| := le_abs_self _
        _ ≤ specNorm W * nuclearNorm (Bs + NB) := abs_matInner_le_specNorm_mul_nuclearNorm _ _
        _ ≤ 1 * nuclearNorm (Bs + NB) :=
            mul_le_mul_of_nonneg_right hWspec (nuclearNorm_nonneg _)
        _ = nuclearNorm (Bs + NB) := one_mul _
    have hexp : matInner W (Bs + NB) =
        nuclearNorm Bs + matInner (polarFactor Bs) NB + nuclearNorm (projTPerp Bs NB) := by
      dsimp [W]
      rw [matInner_add_left, matInner_add_right, matInner_add_right,
          matInner_polarFactor_self, matInner_polarFactor_projTPerp_left,
          matInner_polarFactor_projTPerp_eq_nuclearNorm]
      ring
    have h2 : matInner (polarFactor Bs) NB =
        matInner Q NB - matInner (projTPerp Bs Q) (projTPerp Bs NB) := by
      rw [hpol, ← hPTQ]
      have hdecomp : projT Bs Q = Q - projTPerp Bs Q :=
        eq_sub_of_add_eq (projT_add_projTPerp Bs Q)
      rw [hdecomp, matInner_sub_left, matInner_projTPerp_self]
    have h3 : matInner (projTPerp Bs Q) (projTPerp Bs NB) ≤
        specNorm (projTPerp Bs Q) * nuclearNorm (projTPerp Bs NB) :=
      (le_abs_self _).trans (abs_matInner_le_specNorm_mul_nuclearNorm _ _)
    linarith
  have hQcancel : matInner Q NA + matInner Q NB = 0 := by
    rw [← matInner_add_right, hsum, matInner_zero_right]
  have hgap :
      (γ - entryMaxNorm (projOmegaComp As Q)) * entryL1Norm (projOmegaComp As NA) +
        (1 - specNorm (projTPerp Bs Q)) * nuclearNorm (projTPerp Bs NB) ≤
      (γ * entryL1Norm A + nuclearNorm B) - (γ * entryL1Norm As + nuclearNorm Bs) := by
    linarith
  have ht1 : 0 ≤ (γ - entryMaxNorm (projOmegaComp As Q)) * entryL1Norm (projOmegaComp As NA) :=
    mul_nonneg (sub_nonneg.mpr hCompQ.le) (entryL1Norm_nonneg _)
  have ht2 : 0 ≤ (1 - specNorm (projTPerp Bs Q)) * nuclearNorm (projTPerp Bs NB) :=
    mul_nonneg (sub_nonneg.mpr hPerpQ.le) (nuclearNorm_nonneg _)
  have hstrict : 0 <
      (γ - entryMaxNorm (projOmegaComp As Q)) * entryL1Norm (projOmegaComp As NA) +
        (1 - specNorm (projTPerp Bs Q)) * nuclearNorm (projTPerp Bs NB) := by
    by_contra hnot
    push_neg at hnot
    have h1z : (γ - entryMaxNorm (projOmegaComp As Q)) * entryL1Norm (projOmegaComp As NA) = 0 := by
      linarith
    have h2z : (1 - specNorm (projTPerp Bs Q)) * nuclearNorm (projTPerp Bs NB) = 0 := by
      linarith
    have hNAc : projOmegaComp As NA = 0 :=
      (entryL1Norm_eq_zero_iff _).mp
        ((mul_eq_zero.mp h1z).resolve_left (sub_ne_zero.mpr (ne_of_gt hCompQ)))
    have hNBp : projTPerp Bs NB = 0 :=
      (nuclearNorm_eq_zero_iff _).mp
        ((mul_eq_zero.mp h2z).resolve_left (sub_ne_zero.mpr (ne_of_gt hPerpQ)))
    have hNAΩ : NA ∈ omegaSpace As := by
      have := projOmega_add_comp As NA
      rw [hNAc, add_zero] at this
      rw [← this]
      exact projOmega_mem As NA
    have hNBT : NB ∈ tangentSpace Bs := by
      have := projT_add_projTPerp Bs NB
      rw [hNBp, add_zero] at this
      rw [← this]
      exact projT_mem_tangentSpace Bs NB
    have hNA_eq : NA = -NB := eq_neg_of_add_eq_zero_left hsum
    have hNmem : NA ∈ omegaSpace As ⊓ tangentSpace Bs :=
      ⟨hNAΩ, hNA_eq ▸ (tangentSpace Bs).neg_mem hNBT⟩
    rw [htrans] at hNmem
    have hNA0 : NA = 0 := hNmem
    have hNB0 : NB = 0 := by simpa [hNA0] using hsum
    have hAeq : A = As := sub_eq_zero.mp hNA0
    have hBeq : B = Bs := sub_eq_zero.mp hNB0
    exact hne (by ext <;> simp [hAeq, hBeq])
  linarith

-- Existence of dual candidate in direct sum Omega ⊕ T when Omega ∩ T = {0}

private lemma exists_dual_in_direct_sum {n : ℕ}
    (As Bs : Matrix (Fin n) (Fin n) ℝ)
    (htrans : omegaSpace As ⊓ tangentSpace Bs = ⊥)
    (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : X ∈ omegaSpace As) (hY : Y ∈ tangentSpace Bs) :
    ∃ (QΩ QT : Matrix (Fin n) (Fin n) ℝ),
      QΩ ∈ omegaSpace As ∧ QT ∈ tangentSpace Bs ∧
      projOmega As (QΩ + QT) = X ∧ projT Bs (QΩ + QT) = Y := by
  let Ω := omegaSpace As
  let T := tangentSpace Bs
  let L : (Ω × T) →ₗ[ℝ] (Ω × T) :=
    { toFun := fun p =>
        (⟨projOmega As (p.1.1 + p.2.1), projOmega_mem As _⟩,
         ⟨projT Bs (p.1.1 + p.2.1), projT_mem_tangentSpace Bs _⟩)
      map_add' := fun p q => by
        apply Prod.ext <;> apply Subtype.ext
        · change projOmega As (p.1.1 + q.1.1 + (p.2.1 + q.2.1)) =
            projOmega As (p.1.1 + p.2.1) + projOmega As (q.1.1 + q.2.1)
          ext i j
          by_cases hij : As i j = 0 <;> simp [projOmega, hij]; ring
        · change projT Bs (p.1.1 + q.1.1 + (p.2.1 + q.2.1)) =
            projT Bs (p.1.1 + p.2.1) + projT Bs (q.1.1 + q.2.1)
          unfold projT
          simp only [Matrix.mul_add, Matrix.add_mul]
          abel
      map_smul' := fun c p => by
        apply Prod.ext <;> apply Subtype.ext
        · change projOmega As (c • p.1.1 + c • p.2.1) = c • projOmega As (p.1.1 + p.2.1)
          ext i j
          by_cases hij : As i j = 0 <;> simp [projOmega, hij]; ring
        · change projT Bs (c • p.1.1 + c • p.2.1) = c • projT Bs (p.1.1 + p.2.1)
          unfold projT
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_add, smul_sub] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hzero
    have h1 : projOmega As (a + b) = 0 := congr_arg Subtype.val (congr_arg Prod.fst hzero)
    have h2 : projT Bs (a + b) = 0 := congr_arg Subtype.val (congr_arg Prod.snd hzero)
    have hsum0 : matInner (a + b) (a + b) = 0 := by
      calc matInner (a + b) (a + b)
          = matInner (a + b) a + matInner (a + b) b := matInner_add_right _ _ _
        _ = matInner (a + b) (projOmega As a) + matInner (a + b) (projT Bs b) := by
            rw [projOmega_eq_self_of_mem ha, projT_of_mem_tangentSpace hb]
        _ = matInner (projOmega As (a + b)) a + matInner (projT Bs (a + b)) b := by
            rw [← matInner_projOmega_symm, ← matInner_projT_symm]
        _ = 0 := by rw [h1, h2, matInner_zero_left, matInner_zero_left, add_zero]
    have hab : a + b = 0 := (matInner_self_eq_zero _).mp hsum0
    have ha_eq : a = -b := eq_neg_of_add_eq_zero_left hab
    have hmem : a ∈ Ω ⊓ T := ⟨ha, ha_eq ▸ T.neg_mem hb⟩
    rw [htrans] at hmem
    have ha0 : a = 0 := hmem
    have hb0 : b = 0 := by simpa [ha0] using hab
    apply Prod.ext <;> apply Subtype.ext <;> assumption
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨⟨⟨QΩ, hQΩ⟩, ⟨QT, hQT⟩⟩, heq⟩ := hsurj (⟨X, hX⟩, ⟨Y, hY⟩)
  exact ⟨QΩ, QT, hQΩ, hQT,
    congr_arg Subtype.val (congr_arg Prod.fst heq),
    congr_arg Subtype.val (congr_arg Prod.snd heq)⟩

-- Canonical thin SVD extracted from Mathlib singular values (for applying claim_3)

private lemma exists_thin_svd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (k : ℕ) (U V : Matrix (Fin n) (Fin k) ℝ) (σ : Fin k → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ j, 0 < σ j) ∧ B = U * Matrix.diagonal σ * Vᵀ := by
  let T := Matrix.toEuclideanLin B
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < T.singularValues i
  let k := S.card
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let σ : Fin k → ℝ := fun j => T.singularValues (e j).1
  let V : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun r j => (b (e j).1).ofLp r
  let U : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun r j => (σ j)⁻¹ * (T (b (e j).1)).ofLp r
  have hσpos : ∀ j : Fin k, 0 < σ j := fun j => (Finset.mem_filter.mp (e j).2).2
  have hU : Uᵀ * U = 1 := by
    ext j1 j2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hin : ∑ r : Fin n, (σ j1)⁻¹ * (T (b (e j1).1)).ofLp r * ((σ j2)⁻¹ * (T (b (e j2).1)).ofLp r) =
        (σ j1)⁻¹ * (σ j2)⁻¹ * ⟪T (b (e j1).1), T (b (e j2).1)⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hin, svd_inner_T_eq]
    by_cases hj : j1 = j2
    · subst hj
      rw [if_pos rfl, if_pos rfl]
      have hne : T.singularValues (e j1).1 ≠ 0 := ne_of_gt (hσpos j1)
      dsimp only [T, σ] at hne ⊢
      have hinv : ∀ a : ℝ, a ≠ 0 → a⁻¹ * a⁻¹ * a * a = 1 := fun a ha => by field_simp [ha]
      convert hinv _ hne using 1 <;> first | rfl | ring
    · have hne : (e j1).1 ≠ (e j2).1 := fun h => hj (e.injective (Subtype.ext h))
      simp [hne, hj]
  have hV : Vᵀ * V = 1 := by
    ext j1 j2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Matrix.one_apply]
    have hin : ∑ r : Fin n, (b (e j1).1).ofLp r * (b (e j2).1).ofLp r =
        ⟪b (e j1).1, b (e j2).1⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hin, onb_inner_eq_ite b]
    by_cases hj : j1 = j2
    · subst hj; simp
    · have hne : (e j1).1 ≠ (e j2).1 := fun h => hj (e.injective (Subtype.ext h))
      simp [hne, hj]
  have hB : B = U * Matrix.diagonal σ * Vᵀ := by
    apply Matrix.toEuclideanLin.injective
    apply b.toBasis.ext
    intro i
    have hVbi : ∀ j : Fin k, (Vᵀ *ᵥ (b i).ofLp) j = if (e j).1 = i then 1 else 0 := by
      intro j
      change ∑ r : Fin n, (b (e j).1).ofLp r * (b i).ofLp r = _
      have hin : ∑ r : Fin n, (b (e j).1).ofLp r * (b i).ofLp r = ⟪b (e j).1, b i⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [hin, onb_inner_eq_ite b]
    ext r
    change (T (b i)).ofLp r = ((U * Matrix.diagonal σ * Vᵀ) *ᵥ (b i).ofLp) r
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hd : Matrix.diagonal σ *ᵥ (Vᵀ *ᵥ (b i).ofLp) =
        fun j : Fin k => if (e j).1 = i then σ j else 0 := by
      ext j
      rw [Matrix.mulVec_diagonal, hVbi j]
      split_ifs <;> ring
    rw [hd]
    by_cases hi : i ∈ S
    · let j0 : Fin k := e.symm ⟨i, hi⟩
      have hej0 : (e j0).1 = i := by simp [j0]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j0]
      · simp only [hej0, ↓reduceIte, U, Matrix.of_apply]
        have hne : σ j0 ≠ 0 := ne_of_gt (hσpos j0)
        field_simp [hne]
      · intro j _ hne
        have hneq : (e j).1 ≠ i := fun h => hne (e.injective (Subtype.ext (by rw [h, hej0])))
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · have hsv0 : T.singularValues i = 0 := by
        have hle : T.singularValues i ≤ 0 := by
          simpa [S] using hi
        exact le_antisymm hle (T.singularValues_nonneg i)
      rw [svd_T_eq_zero_of_sv_zero B i hsv0]
      simp only [PiLp.zero_apply, Matrix.mulVec, dotProduct]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hneq : (e j).1 ≠ i := fun h => hi (h ▸ (e j).2)
      simp [hneq]
  exact ⟨k, U, V, σ, hU, hV, hσpos, hB⟩

/-- Theorem 2 (theo:main): Main exact recovery theorem under mu(A*) * xi(B*) < 1/6. -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (As Bs : Matrix (Fin n) (Fin n) ℝ),
    As ≠ 0 → Bs ≠ 0 → mu As * xi Bs < 1 / 6 →
    (∀ γ : ℝ,
      xi Bs / (1 - 4 * mu As * xi Bs) < γ →
      γ < (1 - 3 * mu As * xi Bs) / mu As →
      IsUniqueSDPMin (As + Bs) γ As Bs) ∧
    (xi Bs / (1 - 4 * mu As * xi Bs) < Real.sqrt (3 * xi Bs / (2 * mu As)) ∧
     Real.sqrt (3 * xi Bs / (2 * mu As)) < (1 - 3 * mu As * xi Bs) / mu As)

theorem prove_claim_4 : claim_4 := by
  intro n As Bs hA hB hlt
  have hμpos : 0 < mu As := mu_pos_of_ne_zero hA
  have hξpos : 0 < xi Bs := xi_pos_of_ne_zero hB
  have h12 : 0 < 1 - 2 * mu As * xi Bs := by nlinarith
  have h14 : 0 < 1 - 4 * mu As * xi Bs := by nlinarith
  have h13 : 0 < 1 - 3 * mu As * xi Bs := by nlinarith
  have hrec : ∀ γ : ℝ,
      xi Bs / (1 - 4 * mu As * xi Bs) < γ →
      γ < (1 - 3 * mu As * xi Bs) / mu As →
      IsUniqueSDPMin (As + Bs) γ As Bs := by
    intro γ hγlo hγhi
    have hγpos : 0 < γ := lt_trans (div_pos hξpos h14) hγlo
    have htrans : omegaSpace As ⊓ tangentSpace Bs = ⊥ :=
      prove_claim_1 n As Bs (by linarith)
    obtain ⟨k, U, V, σ, hU, hV, hσpos, hBsvd⟩ := exists_thin_svd Bs
    have hpol : polarFactor Bs = U * Vᵀ := polarFactor_eq_of_thin_svd hU hV hσpos hBsvd
    have hUVmem : U * Vᵀ ∈ tangentSpace Bs := by
      rw [← hpol]
      exact mem_tangentSpace_of_projCol_mul (projCol_mul_polarFactor Bs)
    have hUVspec : specNorm (U * Vᵀ) ≤ 1 := by
      rw [← hpol]
      exact specNorm_polarFactor_le_one Bs
    have hSmem : γ • signMatrix As ∈ omegaSpace As :=
      (omegaSpace As).smul_mem γ (signMatrix_mem_omegaSpace As)
    have hSmax : entryMaxNorm (γ • signMatrix As) ≤ γ := by
      rw [entryMaxNorm_smul, abs_of_pos hγpos]
      calc γ * entryMaxNorm (signMatrix As) ≤ γ * 1 :=
            mul_le_mul_of_nonneg_left (entryMaxNorm_signMatrix_le_one As) hγpos.le
        _ = γ := mul_one γ
    obtain ⟨QΩ, QT, hQΩ, hQT, hPΩQ, hPTQ⟩ :=
      exists_dual_in_direct_sum As Bs htrans (γ • signMatrix As) (U * Vᵀ) hSmem hUVmem
    let Q := QΩ + QT
    let eΩ := QΩ - γ • signMatrix As
    let eT := QT - U * Vᵀ
    have heΩ_mem : eΩ ∈ omegaSpace As := (omegaSpace As).sub_mem hQΩ hSmem
    have heT_mem : eT ∈ tangentSpace Bs := (tangentSpace Bs).sub_mem hQT hUVmem
    have hQΩ_eq : QΩ = γ • signMatrix As + eΩ := by simp [eΩ]
    have hQT_eq : QT = U * Vᵀ + eT := by simp [eT]
    have heΩ_eq : eΩ = -projOmega As QT := by
      have h1 : projOmega As (QΩ + QT) = QΩ + projOmega As QT := by
        have hlin : projOmega As (QΩ + QT) = projOmega As QΩ + projOmega As QT := by
          ext i j; by_cases hij : As i j = 0 <;> simp [projOmega, hij]
        rw [hlin, projOmega_eq_self_of_mem hQΩ]
      have h2 : QΩ + projOmega As QT = γ • signMatrix As := by rwa [← h1]
      dsimp [eΩ]
      calc QΩ - γ • signMatrix As = QΩ - (QΩ + projOmega As QT) := by rw [h2]
        _ = -projOmega As QT := by abel
    have heT_eq : eT = -projT Bs QΩ := by
      have h1 : projT Bs (QΩ + QT) = projT Bs QΩ + QT := by
        have hlin : projT Bs (QΩ + QT) = projT Bs QΩ + projT Bs QT := by
          unfold projT; simp only [Matrix.mul_add, Matrix.add_mul]; abel
        rw [hlin, projT_of_mem_tangentSpace hQT]
      have h2 : projT Bs QΩ + QT = U * Vᵀ := by rwa [← h1]
      dsimp [eT]
      calc QT - U * Vᵀ = QT - (projT Bs QΩ + QT) := by rw [h2]
        _ = -projT Bs QΩ := by abel
    have heΩ_bd : entryMaxNorm eΩ ≤ xi Bs * (1 + specNorm eT) := by
      rw [heΩ_eq, entryMaxNorm_neg]
      calc entryMaxNorm (projOmega As QT)
          ≤ entryMaxNorm QT := entryMaxNorm_projOmega_le As QT
        _ ≤ xi Bs * specNorm QT := entryMaxNorm_le_xi_mul_specNorm hQT
        _ ≤ xi Bs * (specNorm (U * Vᵀ) + specNorm eT) := by
            rw [hQT_eq]
            exact mul_le_mul_of_nonneg_left (specNorm_add_le _ _) (xi_nonneg Bs)
        _ ≤ xi Bs * (1 + specNorm eT) :=
            mul_le_mul_of_nonneg_left (add_le_add hUVspec le_rfl) (xi_nonneg Bs)
    have heT_bd : specNorm eT ≤ 2 * mu As * (γ + entryMaxNorm eΩ) := by
      rw [heT_eq, specNorm_neg]
      calc specNorm (projT Bs QΩ)
          ≤ 2 * specNorm QΩ := specNorm_projT_le Bs QΩ
        _ ≤ 2 * (mu As * entryMaxNorm QΩ) :=
            mul_le_mul_of_nonneg_left (specNorm_le_mu_mul_entryMaxNorm hQΩ) (by norm_num)
        _ ≤ 2 * (mu As * (entryMaxNorm (γ • signMatrix As) + entryMaxNorm eΩ)) := by
            rw [hQΩ_eq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (entryMaxNorm_add_le _ _) (mu_nonneg As)) (by norm_num)
        _ ≤ 2 * (mu As * (γ + entryMaxNorm eΩ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hSmax le_rfl) (mu_nonneg As)) (by norm_num)
        _ = 2 * mu As * (γ + entryMaxNorm eΩ) := by ring
    have heT_bound : specNorm eT ≤ (2 * γ * mu As + 2 * xi Bs * mu As) / (1 - 2 * mu As * xi Bs) := by
      rw [le_div_iff₀ h12]
      nlinarith
    have heΩ_bound : entryMaxNorm eΩ ≤ (xi Bs + 2 * γ * xi Bs * mu As) / (1 - 2 * mu As * xi Bs) := by
      rw [le_div_iff₀ h12]
      nlinarith
    have hPerpQ : specNorm (projTPerp Bs Q) < 1 := by
      have hPQ : projTPerp Bs Q = projTPerp Bs QΩ := by
        have hlin : projTPerp Bs (QΩ + QT) = projTPerp Bs QΩ + projTPerp Bs QT := by
          unfold projTPerp; simp only [Matrix.mul_add, Matrix.add_mul]
        rw [hlin, ← projT_of_mem_tangentSpace hQT, projTPerp_projT, add_zero]
      rw [hPQ]
      calc specNorm (projTPerp Bs QΩ)
          ≤ specNorm QΩ := specNorm_projTPerp_le Bs QΩ
        _ ≤ mu As * entryMaxNorm QΩ := specNorm_le_mu_mul_entryMaxNorm hQΩ
        _ ≤ mu As * (γ + entryMaxNorm eΩ) := by
            rw [hQΩ_eq]
            refine mul_le_mul_of_nonneg_left ?_ (mu_nonneg As)
            exact (entryMaxNorm_add_le _ _).trans (add_le_add hSmax le_rfl)
        _ ≤ mu As * (γ + (xi Bs + 2 * γ * xi Bs * mu As) / (1 - 2 * mu As * xi Bs)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl heΩ_bound) (mu_nonneg As)
        _ = mu As * (γ + xi Bs) / (1 - 2 * mu As * xi Bs) := by
            have hne : 1 - 2 * mu As * xi Bs ≠ 0 := ne_of_gt h12
            rw [eq_div_iff hne, mul_assoc, add_mul, div_mul_cancel₀ _ hne]
            ring
        _ < 1 := by
            rw [div_lt_one h12]
            have hmul : γ * mu As < 1 - 3 * mu As * xi Bs := (lt_div_iff₀ hμpos).mp hγhi
            linarith
    have hCompQ : entryMaxNorm (projOmegaComp As Q) < γ := by
      have hCQ : projOmegaComp As Q = projOmegaComp As QT := by
        have hlin : projOmegaComp As (QΩ + QT) = projOmegaComp As QΩ + projOmegaComp As QT := by
          ext i j; by_cases hij : As i j = 0 <;> simp [projOmegaComp, projOmega, hij]
        have hz : projOmegaComp As QΩ = 0 := by
          rw [← projOmega_eq_self_of_mem hQΩ]
          ext i j; by_cases hij : As i j = 0 <;> simp [projOmegaComp, projOmega, hij]
        rw [hlin, hz, zero_add]
      rw [hCQ]
      calc entryMaxNorm (projOmegaComp As QT)
          ≤ entryMaxNorm QT := entryMaxNorm_projOmegaComp_le As QT
        _ ≤ xi Bs * specNorm QT := entryMaxNorm_le_xi_mul_specNorm hQT
        _ ≤ xi Bs * (1 + specNorm eT) := by
            rw [hQT_eq]
            refine mul_le_mul_of_nonneg_left ?_ (xi_nonneg Bs)
            exact (specNorm_add_le _ _).trans (add_le_add hUVspec le_rfl)
        _ ≤ xi Bs * (1 + (2 * γ * mu As + 2 * xi Bs * mu As) / (1 - 2 * mu As * xi Bs)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl heT_bound) (xi_nonneg Bs)
        _ = xi Bs * (1 + 2 * γ * mu As) / (1 - 2 * mu As * xi Bs) := by
            have hne : 1 - 2 * mu As * xi Bs ≠ 0 := ne_of_gt h12
            rw [eq_div_iff hne, mul_assoc, add_mul, div_mul_cancel₀ _ hne]
            ring
        _ < γ := by
            rw [div_lt_iff₀ h12]
            have hmul : xi Bs < γ * (1 - 4 * mu As * xi Bs) := (div_lt_iff₀ h14).mp hγlo
            linarith
    exact prove_claim_3 n As Bs γ k U V σ hU hV hσpos hBsvd htrans
      ⟨Q, hPTQ, hPΩQ, hPerpQ, hCompQ⟩
  refine ⟨hrec, ?_, ?_⟩
  · rw [div_lt_iff₀ h14]
    have hsq : (xi Bs) ^ 2 < (Real.sqrt (3 * xi Bs / (2 * mu As)) * (1 - 4 * mu As * xi Bs)) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hξpos.le) (mul_nonneg (by norm_num) hμpos.le))]
      have hkey : 2 * (mu As * xi Bs) < 3 * (1 - 4 * (mu As * xi Bs)) ^ 2 := by nlinarith
      have hmul_key : xi Bs * (2 * (mu As * xi Bs)) < xi Bs * (3 * (1 - 4 * (mu As * xi Bs)) ^ 2) :=
        mul_lt_mul_of_pos_left hkey hξpos
      rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos (by norm_num) hμpos)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg _) h14.le) hsq
  · rw [lt_div_iff₀ hμpos]
    have hsq : (Real.sqrt (3 * xi Bs / (2 * mu As)) * mu As) ^ 2 < (1 - 3 * mu As * xi Bs) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hξpos.le) (mul_nonneg (by norm_num) hμpos.le))]
      have hkey : 3 * (mu As * xi Bs) < 2 * (1 - 3 * (mu As * xi Bs)) ^ 2 := by nlinarith
      have hsimp : 3 * xi Bs / (2 * mu As) * mu As ^ 2 = 3 * (mu As * xi Bs) / 2 := by
        field_simp [ne_of_gt hμpos]
      rw [hsimp]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 h13.le hsq

/-- Proposition 3 (prop:sp): Degree bounds on mu(A): deg_min(A) ≤ mu(A) ≤ deg_max(A). -/
def claim_5 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ),
    (degMin A : ℝ) ≤ mu A ∧ mu A ≤ (degMax A : ℝ)

theorem prove_claim_5 : claim_5 := by
  intro n hn A
  constructor
  · -- Lower bound: test indicator matrix of support(A) with x = y = (1/sqrt(n)) * 1
    let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if A i j ≠ 0 then 1 else 0
    have hNmem : N ∈ omegaSpace A := by
      intro i j h; simp [N, h]
    have hNmax : entryMaxNorm N ≤ 1 := by
      rw [entryMaxNorm_le_iff _ zero_le_one]
      intro i j
      simp only [N, Matrix.of_apply]
      split_ifs <;> norm_num
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let s : ℝ := (Real.sqrt (n : ℝ))⁻¹
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => s)
    have hnorm : ‖ones‖ = 1 := by
      have hsq : ‖ones‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [ones, Real.norm_eq_abs, sq_abs, s, inv_pow,
          Real.sq_sqrt hnpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (ne_of_gt hnpos)
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
    have hquad : ⟪ones, Matrix.toEuclideanLin N ones⟫ ≤ specNorm N := by
      calc ⟪ones, Matrix.toEuclideanLin N ones⟫
          ≤ |⟪ones, Matrix.toEuclideanLin N ones⟫| := le_abs_self _
        _ ≤ ‖ones‖ * ‖Matrix.toEuclideanLin N ones‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ones‖ * (specNorm N * ‖ones‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le N ones) (norm_nonneg _)
        _ = specNorm N := by rw [hnorm]; ring
    have hval : ⟪ones, Matrix.toEuclideanLin N ones⟫ = (∑ i : Fin n, (rowDeg A i : ℝ)) / (n : ℝ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp_eq,
        Matrix.mulVec, dotProduct, ones, N, Matrix.of_apply, s]
      have hrow : ∀ i : Fin n,
          (∑ j : Fin n, (if A i j ≠ 0 then (1 : ℝ) else 0) * (Real.sqrt n)⁻¹) * (Real.sqrt n)⁻¹ =
            (rowDeg A i : ℝ) * ((Real.sqrt n)⁻¹) ^ 2 := by
        intro i
        rw [← Finset.sum_mul, mul_assoc, ← sq]
        congr 1
        rw [rowDeg, Finset.sum_boole]
      simp_rw [hrow, ← Finset.sum_mul, inv_pow, Real.sq_sqrt hnpos.le, div_eq_mul_inv]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_lb : (n : ℝ) * (degMin A : ℝ) ≤ ∑ i : Fin n, (rowDeg A i : ℝ) := by
      calc (n : ℝ) * (degMin A : ℝ)
          = ∑ _i : Fin n, (degMin A : ℝ) := by simp
        _ ≤ ∑ i : Fin n, (rowDeg A i : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : degMin A ≤ min (rowDeg A i) (colDeg A i) := by
              unfold degMin
              rw [dif_pos hne]
              exact Finset.inf'_le _ (Finset.mem_univ i)
            exact_mod_cast h1.trans (min_le_left _ _)
    have hdeg_le : (degMin A : ℝ) ≤ ⟪ones, Matrix.toEuclideanLin N ones⟫ := by
      rw [hval, le_div_iff₀ hnpos]
      linarith
    exact hdeg_le.trans (hquad.trans (le_mu hNmem hNmax))
  · -- Upper bound: Schur test using AM-GM
    have hbd : ∀ N ∈ omegaSpace A, entryMaxNorm N ≤ 1 → specNorm N ≤ (degMax A : ℝ) := by
      intro N hNΩ hNmax
      refine specNorm_le_bound N (Nat.cast_nonneg _) fun y => ?_
      have hsq : ‖Matrix.toEuclideanLin N y‖ ^ 2 ≤ ((degMax A : ℝ) * ‖y‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hrow : ∀ i : Fin n,
            ‖(Matrix.toEuclideanLin N y).ofLp i‖ ^ 2 ≤
              (rowDeg A i : ℝ) * ∑ j : Fin n, (if A i j ≠ 0 then (y.ofLp j) ^ 2 else 0) := by
          intro i
          rw [Real.norm_eq_abs, sq_abs]
          change (∑ j : Fin n, N i j * y.ofLp j) ^ 2 ≤ _
          have hfilt : ∑ j : Fin n, N i j * y.ofLp j =
              ∑ j ∈ Finset.univ.filter (fun j => A i j ≠ 0), N i j * y.ofLp j := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro j _ hj
            have hz : A i j = 0 := by simpa using hj
            simp [hNΩ i j hz]
          rw [hfilt]
          calc (∑ j ∈ Finset.univ.filter (fun j => A i j ≠ 0), N i j * y.ofLp j) ^ 2
              ≤ (∑ j ∈ Finset.univ.filter (fun j => A i j ≠ 0), (N i j) ^ 2) *
                  (∑ j ∈ Finset.univ.filter (fun j => A i j ≠ 0), (y.ofLp j) ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
            _ ≤ (∑ _j ∈ Finset.univ.filter (fun j => A i j ≠ 0), (1 : ℝ)) *
                  (∑ j ∈ Finset.univ.filter (fun j => A i j ≠ 0), (y.ofLp j) ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                refine Finset.sum_le_sum fun j _ => ?_
                have h1 : |N i j| ≤ 1 := (abs_le_entryMaxNorm N i j).trans hNmax
                rw [← sq_abs (N i j)]
                nlinarith [abs_nonneg (N i j)]
            _ = (rowDeg A i : ℝ) * ∑ j : Fin n, (if A i j ≠ 0 then (y.ofLp j) ^ 2 else 0) := by
                simp [rowDeg, Finset.sum_filter]
        have hcol_le : ∀ j : Fin n,
            ∑ i : Fin n, (if A i j ≠ 0 then (y.ofLp j) ^ 2 else 0) =
              (colDeg A j : ℝ) * (y.ofLp j) ^ 2 := by
          intro j
          rw [← Finset.sum_filter]
          simp [colDeg]
        have hrdeg : ∀ i : Fin n, (rowDeg A i : ℝ) ≤ (degMax A : ℝ) := fun i => by
          have : rowDeg A i ≤ degMax A :=
            (le_max_left _ _).trans (Finset.le_sup (f := fun r => max (rowDeg A r) (colDeg A r)) (Finset.mem_univ i))
          exact_mod_cast this
        have hcdeg : ∀ j : Fin n, (colDeg A j : ℝ) ≤ (degMax A : ℝ) := fun j => by
          have : colDeg A j ≤ degMax A :=
            (le_max_right _ _).trans (Finset.le_sup (f := fun r => max (rowDeg A r) (colDeg A r)) (Finset.mem_univ j))
          exact_mod_cast this
        calc ∑ i : Fin n, ‖(Matrix.toEuclideanLin N y).ofLp i‖ ^ 2
            ≤ ∑ i : Fin n, (rowDeg A i : ℝ) * ∑ j : Fin n, (if A i j ≠ 0 then (y.ofLp j) ^ 2 else 0) :=
              Finset.sum_le_sum fun i _ => hrow i
          _ ≤ ∑ i : Fin n, (degMax A : ℝ) * ∑ j : Fin n, (if A i j ≠ 0 then (y.ofLp j) ^ 2 else 0) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (hrdeg i) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          _ = (degMax A : ℝ) * ∑ j : Fin n, ∑ i : Fin n, (if A i j ≠ 0 then (y.ofLp j) ^ 2 else 0) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ = (degMax A : ℝ) * ∑ j : Fin n, (colDeg A j : ℝ) * (y.ofLp j) ^ 2 := by
              simp_rw [hcol_le]
          _ ≤ (degMax A : ℝ) * ∑ j : Fin n, (degMax A : ℝ) * (y.ofLp j) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcdeg j) (sq_nonneg _))
                (Nat.cast_nonneg _)
          _ = ((degMax A : ℝ) * ‖y‖) ^ 2 := by
              rw [← Finset.mul_sum, mul_pow]
              have hny : ∑ j : Fin n, (y.ofLp j) ^ 2 = ‖y‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
              rw [hny]; ring
      exact le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg y))
    unfold mu
    refine csSup_le (mu_nonempty A) ?_
    rintro r ⟨N, hNΩ, hNmax, rfl⟩
    exact hbd N hNΩ hNmax

/-- Proposition 4 (prop:lr): Incoherence bounds on xi(B): inc(B) ≤ xi(B) ≤ 2 * inc(B). -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
    inc B ≤ xi B ∧ xi B ≤ 2 * inc B

private lemma norm_proj_single_le_beta {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    ‖S.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ≤ subspaceBeta S := by
  have h : ‖S.starProjection (EuclideanSpace.single i (1 : ℝ))‖₊ ≤
      Finset.univ.sup fun j : Fin n => ‖S.starProjection (EuclideanSpace.single j (1 : ℝ))‖₊ :=
    Finset.le_sup (f := fun j : Fin n => ‖S.starProjection (EuclideanSpace.single j (1 : ℝ))‖₊)
      (Finset.mem_univ i)
  exact_mod_cast h

private lemma subspaceBeta_nonneg {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : 0 ≤ subspaceBeta S :=
  NNReal.coe_nonneg _

theorem prove_claim_6 : claim_6 := by
  intro n B
  constructor
  · -- Lower bound: max(beta(row(B)), beta(col(B))) ≤ xi(B)
    refine max_le ?_ ?_
    · -- beta(row(B)) ≤ xi(B)
      unfold subspaceBeta
      have hsup : (Finset.univ.sup fun j : Fin n =>
          ‖(rowSpace B).starProjection (EuclideanSpace.single j (1 : ℝ))‖₊) ≤
          ⟨xi B, xi_nonneg B⟩ := by
        refine Finset.sup_le fun j _ => ?_
        change ‖(rowSpace B).starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ xi B
        let p := (rowSpace B).starProjection (EuclideanSpace.single j (1 : ℝ))
        by_cases hp : ‖p‖ = 0
        · rw [hp]; exact xi_nonneg B
        · have hppos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp)
          let v : EuclideanSpace ℝ (Fin n) := (‖p‖)⁻¹ • p
          have hvnorm : ‖v‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hppos), inv_mul_cancel₀ hp]
          have hvmem : v ∈ rowSpace B :=
            (rowSpace B).smul_mem _ ((rowSpace B).starProjection_apply_mem _)
          let M : Matrix (Fin n) (Fin n) ℝ :=
            Matrix.vecMulVec (EuclideanSpace.single j (1 : ℝ)).ofLp v.ofLp
          have hMrow : M * projRow B = M := by
            refine mul_projRow_eq_self_of_row fun x => ?_
            have heq : Matrix.toEuclideanLin Mᵀ x = ⟪EuclideanSpace.single j (1 : ℝ), x⟫ • v := by
              ext r
              simp only [M, toEuclideanLin_ofLp_eq, Matrix.mulVec, Matrix.transpose_apply,
                Matrix.vecMulVec_apply, dotProduct, PiLp.smul_apply, smul_eq_mul,
                PiLp.inner_apply, RCLike.inner_apply, conj_trivial, single_ofLp_eq,
                mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
            rw [heq]
            exact (rowSpace B).smul_mem _ hvmem
          have hMmem : M ∈ tangentSpace B := mem_tangentSpace_of_mul_projRow hMrow
          have hMspec : specNorm M ≤ 1 := by
            calc specNorm M ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ * ‖v‖ :=
                  specNorm_vecMulVec_le _ _
              _ = 1 := by simp [PiLp.norm_single, hvnorm]
          have hentry : ‖p‖ = |M j j| := by
            have hMjj : M j j = (‖p‖)⁻¹ * ⟪EuclideanSpace.single j (1 : ℝ), p⟫ := by
              simp [M, v, Matrix.vecMulVec_apply, PiLp.inner_apply]
            have hinner : ⟪EuclideanSpace.single j (1 : ℝ), p⟫ = ‖p‖ ^ 2 := by
              calc ⟪EuclideanSpace.single j (1 : ℝ), p⟫
                  = ⟪EuclideanSpace.single j (1 : ℝ), (rowSpace B).starProjection p⟫ := by
                      rw [(rowSpace B).starProjection_eq_self_iff.mpr ((rowSpace B).starProjection_apply_mem _)]
                _ = ⟪(rowSpace B).starProjection (EuclideanSpace.single j (1 : ℝ)), p⟫ :=
                      starProjection_inner_comm (rowSpace B) _ _
                _ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
            rw [hMjj, hinner]
            have he : (‖p‖)⁻¹ * ‖p‖ ^ 2 = ‖p‖ := by field_simp [hp]
            rw [he, abs_of_pos hppos]
          calc ‖p‖ = |M j j| := hentry
            _ ≤ entryMaxNorm M := abs_le_entryMaxNorm M j j
            _ ≤ xi B := le_xi hMmem hMspec
      exact_mod_cast hsup
    · -- beta(col(B)) ≤ xi(B)
      unfold subspaceBeta
      have hsup : (Finset.univ.sup fun i : Fin n =>
          ‖(colSpace B).starProjection (EuclideanSpace.single i (1 : ℝ))‖₊) ≤
          ⟨xi B, xi_nonneg B⟩ := by
        refine Finset.sup_le fun i _ => ?_
        change ‖(colSpace B).starProjection (EuclideanSpace.single i (1 : ℝ))‖ ≤ xi B
        let p := (colSpace B).starProjection (EuclideanSpace.single i (1 : ℝ))
        by_cases hp : ‖p‖ = 0
        · rw [hp]; exact xi_nonneg B
        · have hppos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp)
          let u : EuclideanSpace ℝ (Fin n) := (‖p‖)⁻¹ • p
          have hunorm : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hppos), inv_mul_cancel₀ hp]
          have humem : u ∈ colSpace B :=
            (colSpace B).smul_mem _ ((colSpace B).starProjection_apply_mem _)
          let M : Matrix (Fin n) (Fin n) ℝ :=
            Matrix.vecMulVec u.ofLp (EuclideanSpace.single i (1 : ℝ)).ofLp
          have hMcol : projCol B * M = M := by
            refine projCol_mul_eq_self_of_col fun x => ?_
            have heq : Matrix.toEuclideanLin M x = ⟪EuclideanSpace.single i (1 : ℝ), x⟫ • u := by
              ext r
              simp only [M, toEuclideanLin_ofLp_eq, Matrix.mulVec, Matrix.vecMulVec_apply,
                dotProduct, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
                conj_trivial, single_ofLp_eq, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
                zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
            rw [heq]
            exact (colSpace B).smul_mem _ humem
          have hMmem : M ∈ tangentSpace B := mem_tangentSpace_of_projCol_mul hMcol
          have hMspec : specNorm M ≤ 1 := by
            calc specNorm M ≤ ‖u‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                  specNorm_vecMulVec_le _ _
              _ = 1 := by simp [PiLp.norm_single, hunorm]
          have hentry : ‖p‖ = |M i i| := by
            have hMii : M i i = (‖p‖)⁻¹ * ⟪EuclideanSpace.single i (1 : ℝ), p⟫ := by
              simp [M, u, Matrix.vecMulVec_apply, single_ofLp_eq, PiLp.inner_apply]
            have hinner : ⟪EuclideanSpace.single i (1 : ℝ), p⟫ = ‖p‖ ^ 2 := by
              calc ⟪EuclideanSpace.single i (1 : ℝ), p⟫
                  = ⟪EuclideanSpace.single i (1 : ℝ), (colSpace B).starProjection p⟫ := by
                      rw [(colSpace B).starProjection_eq_self_iff.mpr ((colSpace B).starProjection_apply_mem _)]
                _ = ⟪(colSpace B).starProjection (EuclideanSpace.single i (1 : ℝ)), p⟫ :=
                      starProjection_inner_comm (colSpace B) _ _
                _ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
            rw [hMii, hinner]
            have he : (‖p‖)⁻¹ * ‖p‖ ^ 2 = ‖p‖ := by field_simp [hp]
            rw [he, abs_of_pos hppos]
          calc ‖p‖ = |M i i| := hentry
            _ ≤ entryMaxNorm M := abs_le_entryMaxNorm M i i
            _ ≤ xi B := le_xi hMmem hMspec
      exact_mod_cast hsup
  · -- Upper bound: xi(B) ≤ 2 * inc(B)
    unfold xi
    refine csSup_le (xi_nonempty B) ?_
    rintro r ⟨M, hMT, hMspec, rfl⟩
    have hbd : entryMaxNorm M ≤ subspaceBeta (colSpace B) + subspaceBeta (rowSpace B) := by
      rw [entryMaxNorm_le_iff _ (add_nonneg (subspaceBeta_nonneg _) (subspaceBeta_nonneg _))]
      intro i j
      rw [← projT_of_mem_tangentSpace hMT, projT_eq_sum]
      change |(projCol B * M) i j + ((1 - projCol B) * M * projRow B) i j| ≤ _
      have ht1 : |(projCol B * M) i j| ≤ subspaceBeta (colSpace B) := by
        rw [apply_eq_inner_single (projCol B * M) i j]
        have hlin : Matrix.toEuclideanLin (projCol B * M) (EuclideanSpace.single j (1 : ℝ)) =
            (colSpace B).starProjection (Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))) := by
          change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projCol B * M) _ = _
          rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              toEuclideanCLM_coe, toEuclideanCLM_coe, toEuclideanLin_projCol]
        rw [hlin]
        have hsymm : ⟪EuclideanSpace.single i (1 : ℝ),
            (colSpace B).starProjection (Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ)))⟫ =
            ⟪(colSpace B).starProjection (EuclideanSpace.single i (1 : ℝ)),
              Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))⟫ :=
          starProjection_inner_comm (colSpace B) _ _
        rw [hsymm]
        calc |⟪(colSpace B).starProjection (EuclideanSpace.single i (1 : ℝ)),
                Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))⟫|
            ≤ ‖(colSpace B).starProjection (EuclideanSpace.single i (1 : ℝ))‖ *
                ‖Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ subspaceBeta (colSpace B) * (specNorm M * ‖EuclideanSpace.single j (1 : ℝ)‖) :=
              mul_le_mul (norm_proj_single_le_beta (colSpace B) i)
                (norm_toEuclideanLin_le M _) (norm_nonneg _) (subspaceBeta_nonneg _)
          _ ≤ subspaceBeta (colSpace B) * (1 * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (subspaceBeta_nonneg _)
              exact mul_le_mul hMspec (by simp [PiLp.norm_single]) (norm_nonneg _) zero_le_one
          _ = subspaceBeta (colSpace B) := by ring
      have ht2 : |((1 - projCol B) * M * projRow B) i j| ≤ subspaceBeta (rowSpace B) := by
        rw [apply_eq_inner_single ((1 - projCol B) * M * projRow B) i j]
        have hlin : Matrix.toEuclideanLin ((1 - projCol B) * M * projRow B)
            (EuclideanSpace.single j (1 : ℝ)) =
            Matrix.toEuclideanLin ((1 - projCol B) * M)
              ((rowSpace B).starProjection (EuclideanSpace.single j (1 : ℝ))) := by
          change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (((1 - projCol B) * M) * projRow B) _ = _
          rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              toEuclideanCLM_coe, toEuclideanCLM_coe, toEuclideanLin_projRow]
        rw [hlin]
        have hsp : specNorm ((1 - projCol B) * M) ≤ 1 := by
          calc specNorm ((1 - projCol B) * M)
              ≤ specNorm (1 - projCol B) * specNorm M := specNorm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul (specNorm_one_sub_projCol_le_one B) hMspec (specNorm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc |⟪EuclideanSpace.single i (1 : ℝ),
                Matrix.toEuclideanLin ((1 - projCol B) * M)
                  ((rowSpace B).starProjection (EuclideanSpace.single j (1 : ℝ)))⟫|
            ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ *
                ‖Matrix.toEuclideanLin ((1 - projCol B) * M)
                  ((rowSpace B).starProjection (EuclideanSpace.single j (1 : ℝ)))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ 1 * (specNorm ((1 - projCol B) * M) *
                ‖(rowSpace B).starProjection (EuclideanSpace.single j (1 : ℝ))‖) := by
              gcongr
              · simp [PiLp.norm_single]
              · exact norm_toEuclideanLin_le _ _
          _ ≤ 1 * (1 * subspaceBeta (rowSpace B)) := by
              gcongr
              exact norm_proj_single_le_beta (rowSpace B) j
          _ = subspaceBeta (rowSpace B) := by ring
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    unfold inc
    linarith [le_max_left (subspaceBeta (rowSpace B)) (subspaceBeta (colSpace B)),
              le_max_right (subspaceBeta (rowSpace B)) (subspaceBeta (colSpace B))]

/-- Corollary 3 (corl:deginc): Deterministic recovery for bounded-degree sparse and incoherent low-rank matrices. -/
def claim_7 : Prop :=
  ∀ (n : ℕ) (As Bs : Matrix (Fin n) (Fin n) ℝ),
    As ≠ 0 → Bs ≠ 0 → (degMax As : ℝ) * inc Bs < 1 / 12 →
    (∀ γ : ℝ,
      2 * inc Bs / (1 - 8 * (degMax As : ℝ) * inc Bs) < γ →
      γ < (1 - 6 * (degMax As : ℝ) * inc Bs) / (degMax As : ℝ) →
      IsUniqueSDPMin (As + Bs) γ As Bs) ∧
    (2 * inc Bs / (1 - 8 * (degMax As : ℝ) * inc Bs) < Real.sqrt (3 * inc Bs / (degMax As : ℝ)) ∧
     Real.sqrt (3 * inc Bs / (degMax As : ℝ)) < (1 - 6 * (degMax As : ℝ) * inc Bs) / (degMax As : ℝ))

theorem prove_claim_7 : claim_7 := by
  intro n As Bs hA hB hlt
  have hn : 0 < n := by
    by_contra h
    push_neg at h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn0
    apply hA
    ext i
    exact i.elim0
  have hμle : mu As ≤ (degMax As : ℝ) := (prove_claim_5 n hn As).2
  have hξle : xi Bs ≤ 2 * inc Bs := (prove_claim_6 n Bs).2
  have hμpos : 0 < mu As := mu_pos_of_ne_zero hA
  have hξpos : 0 < xi Bs := xi_pos_of_ne_zero hB
  have hdpos : (0 : ℝ) < (degMax As : ℝ) := lt_of_lt_of_le hμpos hμle
  have hincpos : 0 < inc Bs := by linarith
  have hμξlt : mu As * xi Bs < 1 / 6 := by nlinarith
  have h14 : 0 < 1 - 4 * mu As * xi Bs := by nlinarith
  have h18 : 0 < 1 - 8 * (degMax As : ℝ) * inc Bs := by nlinarith
  have h16 : 0 < 1 - 6 * (degMax As : ℝ) * inc Bs := by nlinarith
  have hmain := prove_claim_4 n As Bs hA hB hμξlt
  have hprod : mu As * xi Bs ≤ 2 * (degMax As : ℝ) * inc Bs := by
    calc mu As * xi Bs ≤ (degMax As : ℝ) * (2 * inc Bs) :=
          mul_le_mul hμle hξle hξpos.le hdpos.le
      _ = 2 * (degMax As : ℝ) * inc Bs := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγlo hγhi
    have hlo' : xi Bs / (1 - 4 * mu As * xi Bs) < γ := by
      have hcmp : xi Bs / (1 - 4 * mu As * xi Bs) ≤ 2 * inc Bs / (1 - 8 * (degMax As : ℝ) * inc Bs) := by
        rw [div_le_div_iff₀ h14 h18]
        have h3 : mu As * (xi Bs * inc Bs) ≤ (degMax As : ℝ) * (xi Bs * inc Bs) :=
          mul_le_mul_of_nonneg_right hμle (mul_nonneg hξpos.le hincpos.le)
        linarith
      exact lt_of_le_of_lt hcmp hγlo
    have hhi' : γ < (1 - 3 * mu As * xi Bs) / mu As := by
      have hcmp : (1 - 6 * (degMax As : ℝ) * inc Bs) / (degMax As : ℝ) ≤ (1 - 3 * mu As * xi Bs) / mu As := by
        rw [div_le_div_iff₀ hdpos hμpos]
        have h3 : (degMax As : ℝ) * mu As * xi Bs ≤ (degMax As : ℝ) * mu As * (2 * inc Bs) :=
          mul_le_mul_of_nonneg_left hξle (mul_nonneg hdpos.le hμpos.le)
        linarith
      exact lt_of_lt_of_le hγhi hcmp
    exact hmain.1 γ hlo' hhi'
  · rw [div_lt_iff₀ h18]
    have hsq : (2 * inc Bs) ^ 2 <
        (Real.sqrt (3 * inc Bs / (degMax As : ℝ)) * (1 - 8 * (degMax As : ℝ) * inc Bs)) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hincpos.le) hdpos.le)]
      have hkey : 4 * ((degMax As : ℝ) * inc Bs) < 3 * (1 - 8 * ((degMax As : ℝ) * inc Bs)) ^ 2 := by
        nlinarith
      have hmul_key : inc Bs * (4 * ((degMax As : ℝ) * inc Bs)) <
          inc Bs * (3 * (1 - 8 * ((degMax As : ℝ) * inc Bs)) ^ 2) :=
        mul_lt_mul_of_pos_left hkey hincpos
      rw [div_mul_eq_mul_div, lt_div_iff₀ hdpos]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg _) h18.le) hsq
  · rw [lt_div_iff₀ hdpos]
    have hsq : (Real.sqrt (3 * inc Bs / (degMax As : ℝ)) * (degMax As : ℝ)) ^ 2 <
        (1 - 6 * (degMax As : ℝ) * inc Bs) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hincpos.le) hdpos.le)]
      have hkey : 3 * ((degMax As : ℝ) * inc Bs) < (1 - 6 * ((degMax As : ℝ) * inc Bs)) ^ 2 := by
        nlinarith
      have hsimp : 3 * inc Bs / (degMax As : ℝ) * (degMax As : ℝ) ^ 2 =
          3 * ((degMax As : ℝ) * inc Bs) := by
        field_simp [ne_of_gt hdpos]
      rw [hsimp]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 h16.le hsq

end Audit.A8196
