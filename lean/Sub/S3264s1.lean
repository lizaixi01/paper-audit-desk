import Mathlib
import Audit.A3264
import Audit.A3264s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3264s1

open Matrix

set_option maxHeartbeats 100000 in
theorem class_match (n : ℕ) (hn : 0 < n) (φ : Matrix (Fin n) (Fin n) ℤ) :
    Audit.A3264.printedClassicalHeight hn φ = Audit.A3264s1.Hclass n φ := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold Audit.A3264.printedClassicalHeight Audit.A3264s1.Hclass Audit.A3264s1.absNormInf
  rw [Finset.sup'_eq_csSup_image]
  simp only [Finset.coe_univ]

noncomputable def matOp {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (φ : Matrix (Fin n) (Fin n) ℤ) : V →L[ℝ] V := by
  letI := b.finiteDimensional_of_finite
  exact (Matrix.toLin b b (φ.map (Int.cast : ℤ → ℝ))).toContinuousLinearMap

noncomputable def standardOp (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℤ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  matOp (EuclideanSpace.basisFun (Fin n) ℝ).toBasis φ

set_option maxHeartbeats 100000 in
theorem standard_apply (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    standardOp n φ x = (EuclideanSpace.equiv (Fin n) ℝ).symm
      ((Audit.A3264s1.toRealMat n φ).mulVec (EuclideanSpace.equiv (Fin n) ℝ x)) := by
  ext i
  change (Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (φ.map (Int.cast : ℤ → ℝ)) x) i = _
  have h := congrFun (Matrix.repr_toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (φ.map (Int.cast : ℤ → ℝ)) x) i
  exact h

set_option maxHeartbeats 100000 in
theorem standard_height (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℤ) :
    Audit.A3264.opHeight (EuclideanSpace.basisFun (Fin n) ℝ).toBasis φ = Audit.A3264s1.Hheight n φ := by
  unfold Audit.A3264.opHeight Audit.A3264s1.Hheight Audit.A3264s1.opNormInf
  change max 1 ‖standardOp n φ‖ = _
  simp only [← standard_apply]
  have he : {v : EuclideanSpace ℝ (Fin n) | ‖v‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext v; simp [Metric.mem_closedBall,dist_zero_right]
  rw [he,(standardOp n φ).sSup_unitClosedBall_eq_norm]

set_option maxHeartbeats 100000 in
theorem compare_height (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ φ : Matrix (Fin n) (Fin n) ℤ,
      Audit.A3264.opHeight b φ ≤ K * Audit.A3264s1.Hheight n φ ∧
      Audit.A3264s1.Hheight n φ ≤ K * Audit.A3264.opHeight b φ := by
  letI := b.finiteDimensional_of_finite
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (b.equivFun.trans (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equivFun.symm).toContinuousLinearEquiv
  let K := max 1 (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖)
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hprod : ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ K := le_max_right _ _
  refine ⟨K,hK,fun φ => ?_⟩
  let T := matOp b φ
  let S := standardOp n φ
  have he (x : V) (i : Fin n) : e x i = b.repr x i := by
    exact congrFun ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equivFun.apply_symm_apply (b.equivFun x)) i
  have he' (x : V) : e (T x) = S (e x) := by
    ext i
    rw [he,show S (e x) = standardOp n φ (e x) from rfl,standard_apply]
    change b.repr (Matrix.toLin b b (φ.map (Int.cast : ℤ → ℝ)) x) i =
      ((φ.map (Int.cast : ℤ → ℝ)).mulVec (fun j => e x j)) i
    rw [Matrix.repr_toLin]
    congr 1
  have hT : T = e.symm.toContinuousLinearMap.comp (S.comp e.toContinuousLinearMap) := by
    ext x
    change T x = e.symm (S (e x))
    rw [← he',e.symm_apply_apply]
  have hS : S = e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro x
    change S x = e (T (e.symm x))
    rw [he',e.apply_symm_apply]
  have ht : ‖T‖ ≤ K * ‖S‖ := calc
    ‖T‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖S.comp e.toContinuousLinearMap‖ := by rw [hT]; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖S‖ * ‖e.toContinuousLinearMap‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * ‖S‖ := by ring
    _ ≤ K * ‖S‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  have hs : ‖S‖ ≤ K * ‖T‖ := calc
    ‖S‖ ≤ ‖e.toContinuousLinearMap‖ * ‖T.comp e.symm.toContinuousLinearMap‖ := by rw [hS]; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.toContinuousLinearMap‖ * (‖T‖ * ‖e.symm.toContinuousLinearMap‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * ‖T‖ := by ring
    _ ≤ K * ‖T‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  rw [← standard_height]
  change max 1 ‖T‖ ≤ K * max 1 ‖S‖ ∧ max 1 ‖S‖ ≤ K * max 1 ‖T‖
  constructor
  · exact max_le (hK.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 ‖S‖) hK0))
      (ht.trans (mul_le_mul_of_nonneg_left (le_max_right 1 ‖S‖) hK0))
  · exact max_le (hK.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 ‖T‖) hK0))
      (hs.trans (mul_le_mul_of_nonneg_left (le_max_right 1 ‖T‖) hK0))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3264.claim_1 ↔ Audit.A3264s1.claim_1 := by
  unfold Audit.A3264.claim_1 Audit.A3264s1.claim_1
  constructor
  · intro h n hn
    obtain ⟨C,hC,hh⟩ := h n hn (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    exact ⟨C,hC,fun φ => by simpa only [class_match,standard_height] using hh φ⟩
  · intro h n hn V _ _ b
    obtain ⟨C,hC,hC'⟩ := h n hn
    obtain ⟨K,hK,hK'⟩ := compare_height n V b
    have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
    refine ⟨K*C,mul_pos hk hC,?_⟩
    intro φ
    rw [class_match]
    obtain ⟨h1,h2⟩ := hC' φ
    obtain ⟨h3,h4⟩ := hK' φ
    constructor
    · have h5 := h1.trans h4
      rw [one_div_mul_eq_div] at h5 ⊢
      apply (div_le_iff₀ (mul_pos hk hC)).mpr
      have hh := (div_le_iff₀ hC).mp h5
      convert hh using 1 <;> ring
    · calc
        _ ≤ K * Audit.A3264s1.Hheight n φ := h3
        _ ≤ K * (C * Audit.A3264s1.Hclass n φ) := mul_le_mul_of_nonneg_left h2 hk.le
        _ = _ := by ring

end Sub.S3264s1
