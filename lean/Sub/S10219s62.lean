import Mathlib
import Audit.A10219
import Audit.A10219s62

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s62

open Audit.A10219 Matrix
open scoped Matrix.Norms.L2Operator

variable {m n : ℕ}

private theorem col_bound (A : RMat m n) (i : Fin n) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A.col i)‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (PiLp.single 2 i (1 : ℝ))
  rwa [PiLp.ofLp_single, Matrix.mulVec_single_one, PiLp.norm_single,
    norm_one, mul_one] at h

private theorem col_inner (A B : RMat m n) (i : Fin n) :
    (Aᴴ * B) i i = inner ℝ ((EuclideanSpace.equiv (Fin m) ℝ).symm (A.col i))
      ((EuclideanSpace.equiv (Fin m) ℝ).symm (B.col i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem diag_bound (A B : RMat m n) {a : Fin n → ℝ}
    (h : Bᴴ * B = diagonal a) (ha : ‖A‖ ≤ 1) :
    (Aᴴ * B).trace ≤ ∑ i, Real.sqrt (a i) := by
  unfold Matrix.trace
  apply Finset.sum_le_sum
  intro i _
  have hb : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (B.col i)‖ ^ 2 = a i := by
    rw [← real_inner_self_eq_norm_sq, ← col_inner, h, diagonal_apply_eq]
  rw [diag_apply, col_inner, ← hb, Real.sqrt_sq (norm_nonneg _)]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
  exact mul_le_of_le_one_left (norm_nonneg _) ((col_bound A i).trans ha)

private theorem diag_attain (B : RMat m n) {a : Fin n → ℝ}
    (h : Bᴴ * B = diagonal a) (hp : ∀ i, 0 ≤ a i) :
    ∃ W : RMat m n, ‖W‖ ≤ 1 ∧ (Wᴴ * B).trace = ∑ i, Real.sqrt (a i) := by
  let d := fun i => (Real.sqrt (a i))⁻¹
  have e (i : Fin n) : d i * a i = Real.sqrt (a i) := by
    calc
      _ = (Real.sqrt (a i))⁻¹ * (Real.sqrt (a i) * Real.sqrt (a i)) := by
        rw [Real.mul_self_sqrt (hp i)]
      _ = _ := by by_cases hz : Real.sqrt (a i) = 0 <;> simp [hz]
  have hd : (B * diagonal d)ᴴ * B = diagonal (fun i => Real.sqrt (a i)) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, h, diagonal_conjTranspose, star_trivial,
      diagonal_mul_diagonal]
    exact congrArg diagonal (funext e)
  refine ⟨B * diagonal d, ?_, by rw [hd, trace_diagonal]⟩
  have hs : ‖(B * diagonal d)ᴴ * (B * diagonal d)‖ ≤ 1 := by
    rw [← Matrix.mul_assoc, hd, diagonal_mul_diagonal, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp only [d]
    by_cases hz : Real.sqrt (a i) = 0
    · simp [hz]
    · rw [mul_inv_cancel₀ hz, norm_one]
  rw [l2_opNorm_conjTranspose_mul_self] at hs
  nlinarith

private theorem tr_pair (Y X : RMat m n) : pairing Y X = (Yᴴ * X).trace := by
  unfold pairing trace
  rw [Finset.sum_comm]
  simp [Matrix.mul_apply]

private theorem rot_pair (X Y : RMat m n) (U : RMat n n) (hu : U * Uᴴ = 1) :
    pairing (Y * U) (X * U) = pairing Y X := by
  rw [tr_pair, tr_pair, conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem rot_nuc (X : RMat m n) (U : RMat n n) (hu : U * Uᴴ = 1)
    (hv : Uᴴ * U = 1) (hn : ‖U‖ = 1) : nuc X = nuc (X * U) := by
  unfold nuc
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨Y * U, (l2_opNorm_mul Y U).trans (by rw [hn, mul_one]; exact hY),
      (rot_pair X Y U hu).symm⟩
  · rintro ⟨Y,hY,rfl⟩
    refine ⟨Y * Uᴴ, (l2_opNorm_mul Y Uᴴ).trans ?_, ?_⟩
    · rwa [l2_opNorm_conjTranspose, hn, mul_one]
    · rw [← rot_pair X (Y * Uᴴ) U hu, Matrix.mul_assoc, hv, Matrix.mul_one]

private theorem nuc_eigs (X : RMat m n) (hn : 0 < n) :
    nuc X = ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i) := by
  let h := isHermitian_conjTranspose_mul_self X
  let u := h.eigenvectorUnitary
  let U : RMat n n := u
  let a := h.eigenvalues
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp u.property)
  have hv : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp u.property)
  have hu1 : ‖U‖ = 1 := CStarRing.norm_coe_unitary u
  have hg : (X * U)ᴴ * (X * U) = diagonal a := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ Xᴴ X]
    have g := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at g
    exact g
  have hp : ∀ i, 0 ≤ a i := (posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg
  rw [rot_nuc X U hu hv hu1]
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨Y, hY, he⟩ := diag_attain _ hg hp
    exact ⟨Y,hY,he.symm.trans (tr_pair _ _).symm⟩
  · rintro _ ⟨Y, hY, rfl⟩
    rw [tr_pair]
    exact diag_bound _ _ hg hY

open Audit.A10219s62 Finset

private theorem recovery (M : RMat m n) (hn : 0 < n) (S : Edges m n) :
    ExactRecovery M S ↔ recovered S M := by
  have he (X : RMat m n) : paperNuclearNorm X = nuc X := (nuc_eigs X hn).symm
  unfold ExactRecovery IsNuclearMinimizer
  simp only [he]
  constructor
  · rintro ⟨hM,huniq⟩ Y hy h
    exact huniq Y ⟨hy, fun Z hz => h.trans (hM.2 Z hz)⟩
  · intro h
    have hmin (Y : RMat m n) (hy : IsFeasible M Y S) : nuc M ≤ nuc Y := by
      by_contra! hlt
      exact hlt.ne (congrArg nuc (h Y hy hlt.le))
    have refl : IsFeasible M M S := by intro i j _; rfl
    exact ⟨⟨refl,hmin⟩,fun Y hy => h Y hy.1 (hy.2 M refl)⟩

private theorem uniform_prob (M : RMat m n) (hn : 0 < n) (k : ℕ) :
    uniformFailureProb m n k M = subsetPr m n k (fun S => ¬ recovered S M) := by
  classical
  have h : (univ.filter fun S : Edges m n => S.card = k) = univ.powersetCard k := by
    ext t
    simp [mem_powersetCard]
  unfold uniformFailureProb subsetPr
  rw [← sum_filter, h]
  simp only [failureIndicator, Failure, recovery M hn, sum_boole]
  congr 3
  ext S
  simp

private def grid_equiv (m n : ℕ) : Rows m n ≃ Edges m n where
  toFun := asEdges
  invFun S i := univ.filter fun j => (i,j) ∈ S
  left_inv := by intro S; funext i; ext j; simp [asEdges]
  right_inv := by intro S; ext ⟨i,j⟩; simp [asEdges]

private theorem grid_weight (p : ℝ) (S : Rows m n) :
    gridMass p S = bernoulliWeight p (m*n) (asEdges S).card := by
  have h : (asEdges S).card = ∑ i, (S i).card := by
    rw [asEdges, card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [← card_filter]
    simp
  have le (i : Fin m) (_ : i ∈ univ) : (S i).card ≤ n := by
    simpa using card_le_univ (S i)
  unfold gridMass rowMass bernoulliWeight
  rw [h, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    sum_tsub_distrib univ le]
  simp

private theorem bern_prob (M : RMat m n) (hn : 0 < n) (k : ℕ) :
    bernoulliFailureProb m n k M =
    gridPr (gridRate m n k) (fun S => ¬ recovered (asEdges S) M) := by
  classical
  have hp : paperP m n k = gridRate m n k := by simp [paperP, gridRate]
  unfold bernoulliFailureProb gridPr gridMean
  symm
  refine Fintype.sum_equiv (grid_equiv m n) _ _ ?_
  intro S
  rw [mul_comm, grid_weight, hp]
  have e : grid_equiv m n S = asEdges S := rfl
  rw [e]
  by_cases ho : recovered (asEdges S) M <;>
    simp [failureIndicator, Failure, recovery M hn, ho]

theorem solution : Audit.A10219.claim_62 ↔ Audit.A10219s62.claim_1 := by
  constructor
  · intro h a b k ha hb hk M
    rw [uniform_prob M hb, bern_prob M hb]
    exact h a b k M ha hb hk
  · intro h a b k M ha hb hk
    rw [← uniform_prob M hb, ← bern_prob M hb]
    exact h a b k ha hb hk M

end Sub.S10219s62
