import Mathlib
import Audit.A10219
import Audit.A10219s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s19

open Audit.A10219 Audit.A10219s19 Matrix
open scoped Matrix.Norms.L2Operator

variable {n r : ℕ}

private theorem cols_of_proj {P : RMat n n} (hp : IsOrthogonalProjectionMatrix P r) :
    r ≤ n ∧ ∃ W : RMat n r, frame W ∧ proj W = P := by
  classical
  obtain ⟨hs,hp,ht⟩ := hp
  have h : P.IsHermitian := by rw [isHermitian_iff_isSymm]; exact hs
  let U : RMat n n := h.eigenvectorUnitary
  let a := h.eigenvalues
  have hu : U * Uᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have hv : Uᵀ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have he : Uᵀ * P * U = diagonal a := by
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    exact e
  have hg : P = U * diagonal a * Uᵀ := by
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  have hsq : diagonal a * diagonal a = diagonal a := by
    rw [← he]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hu, Matrix.one_mul, ← Matrix.mul_assoc P P, hp]
  have heach (i : Fin n) : a i = 0 ∨ a i = 1 := by
    have z := congrArg (fun A : RMat n n => A i i) hsq
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at z
    have zz : a i * (a i - 1) = 0 := by rw [mul_sub, z, mul_one, sub_self]
    exact (mul_eq_zero.mp zz).imp_right sub_eq_zero.mp
  let S := Finset.univ.filter fun i => a i = 1
  have hc : S.card = r := by
    have e : ∑ i, a i = (r : ℝ) := h.trace_eq_sum_eigenvalues.symm.trans ht
    apply (Nat.cast_injective (R := ℝ))
    rw [← e]
    unfold S
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    rcases heach i with hx | hx <;> simp [hx]
  let e : Fin r ≃ ↥S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hc])
  let W : RMat n r := Matrix.of fun i k => U i (e k).val
  refine ⟨by rw [← hc]; simpa using Finset.card_le_univ S, W, ?_, ?_⟩
  · unfold frame
    ext i j
    change (Uᵀ * U) (e i).val (e j).val = _
    rw [hv, Matrix.one_apply, Matrix.one_apply]
    simp
  · rw [hg]
    ext i j
    rw [proj, Matrix.mul_apply, Matrix.mul_apply]
    let f := fun k => U i k * U j k
    have hw : (∑ k, W i k * Wᵀ k j) = ∑ k ∈ S, f k := by
      rw [Finset.sum_subtype S (fun k => Iff.rfl) f]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hw]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_diagonal, transpose_apply]
    rcases heach k with hz | hz <;> simp [hz,f]

private theorem proj_of_cols {U : RMat n r} (hu : frame U) :
    IsOrthogonalProjectionMatrix (proj U) r := by
  unfold frame at hu
  unfold proj
  refine ⟨by rw [transpose_mul, transpose_transpose], ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  · rw [trace_mul_comm, hu, trace_one, Fintype.card_fin]

private theorem diag_row (U : RMat n r) (i : Fin n) : proj U i i = rowE U i := by
  simp [proj, Matrix.mul_apply, rowE, pow_two]

private theorem col_row {U : RMat n r} (hu : frame U) (i : Fin n) :
    colNormSq (proj U) i = rowE U i := by
  obtain ⟨hs,hp,_⟩ := proj_of_cols hu
  have e : colNormSq (proj U) i = ((proj U)ᵀ * proj U) i i := by
    simp only [colNormSq, vecNormSq, Matrix.mul_apply, transpose_apply, pow_two]
  rw [e, hs, hp, diag_row]

private theorem coherence_rows {U : RMat n r} (hu : frame U) (hn : 0 < n)
    (hr : 0 < r) (t : ℝ) :
    Audit.A10219s19.coherence (proj U) r ≤ t ↔ ∀ i, rowE U i ≤ t * r / n := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold Audit.A10219s19.coherence maxColNormSq
  simp only [col_row hu]
  rw [mul_comm, ← mul_div_assoc, div_le_iff₀ hr', ← le_div_iff₀ hn']
  exact csSup_le_iff (Finite.bddAbove_range _) (Set.range_nonempty _) |>.trans Set.forall_mem_range

private theorem vec_norm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ = Real.sqrt (vecNormSq x.ofLp) := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, vecNormSq]

private theorem spec_norm (A : RMat n n) : matrixSpectralNorm A = ‖A‖ := by
  unfold matrixSpectralNorm
  rw [Matrix.l2_opNorm_def, ← ContinuousLinearMap.sSup_sphere_eq_norm]
  apply congrArg sSup
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_sphere_zero_iff_norm, vec_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨WithLp.toLp 2 x, (congrArg Real.sqrt hx).trans Real.sqrt_one, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hp : 0 ≤ vecNormSq x.ofLp := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨x.ofLp, ?_, rfl⟩
    rw [← Real.sq_sqrt hp, hx, one_pow]

private theorem eval_coeff (P Q : RMat n n) (i j : Fin n) :
    projectionCoeff P Q i j = P i i + Q j j - P i i * Q j j := by
  have pick (X : RMat n n) : frobeniusInner X (elementaryMatrix i j) = X i j := by
    simp [frobeniusInner, elementaryMatrix, mul_ite]
  have e (k : Fin n) : (P * elementaryMatrix i j) i k = if k = j then P i i else 0 := by
    by_cases h : k = j <;> simp [Matrix.mul_apply, elementaryMatrix, h, mul_ite]
  rw [projectionCoeff, pick, projT, Matrix.sub_apply, Matrix.add_apply, e,
    Matrix.mul_apply (M := P * elementaryMatrix i j)]
  simp only [e]
  simp [Matrix.mul_apply, elementaryMatrix, ite_mul]

private theorem z_weight (U V : RMat n r) (X : RMat n n) :
    zMatrix (proj U) (proj V) X = weightedLeverage U V X := by
  ext i j
  simp [zMatrix, Matrix.sum_apply, eval_coeff, diag_row, elementaryMatrix,
    weightedLeverage, leverage, mul_ite]

theorem solution : Audit.A10219.claim_19 ↔ Audit.A10219s19.claim_1 := by
  constructor
  · intro h n r hn hr u hu P Q hp hq cp cq X
    obtain ⟨hrn,U,hU,rfl⟩ := cols_of_proj hp
    obtain ⟨_,V,hV,rfl⟩ := cols_of_proj hq
    rw [z_weight, spec_norm, spec_norm]
    exact h n r U V u hr hrn hU hV hu
      ⟨(coherence_rows hU hn hr u).mp cp, (coherence_rows hV hn hr u).mp cq⟩ X
  · intro h n r U V u hr hrn hU hV hu hrows X
    have hn := hr.trans_le hrn
    have t := h n r hn hr u hu (proj U) (proj V) (proj_of_cols hU) (proj_of_cols hV)
      ((coherence_rows hU hn hr u).mpr hrows.1) ((coherence_rows hV hn hr u).mpr hrows.2) X
    rw [z_weight, spec_norm, spec_norm] at t
    exact t

end Sub.S10219s19
