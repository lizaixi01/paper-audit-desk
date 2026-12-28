import Mathlib
import Audit.A10219
import Audit.A10219s59

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s59

open Audit.A10219 Audit.A10219s59 Matrix
variable {m n r : ℕ}

private noncomputable def asVec :
    RMat m n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun X := WithLp.toLp 2 fun p => X p.1 p.2
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inner_vec (X Y : RMat m n) :
    inner ℝ (asVec X) (asVec Y) = Audit.A10219s59.frob X Y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct, Fintype.sum_prod_type]
  rfl

private theorem orth_op (S : Submodule ℝ (RMat m n)) :
    ∃ P, IsOrthProjectionOperator S P := by
  let T := S.map asVec.toLinearMap
  have mem (X : RMat m n) : asVec X ∈ T ↔ X ∈ S := by
    constructor
    · rintro ⟨Y,hY,e⟩
      exact (asVec.injective (show asVec Y = asVec X from e)) ▸ hY
    · intro hX
      exact ⟨X,hX,rfl⟩
  let P := asVec.symm.toLinearMap.comp (T.starProjection.toLinearMap.comp asVec.toLinearMap)
  have eq (X : RMat m n) : asVec (P X) = T.starProjection (asVec X) :=
    asVec.apply_symm_apply _
  refine ⟨P, ?_, ?_, ?_⟩
  · intro X hX
    exact asVec.injective ((eq X).trans (Submodule.starProjection_eq_self_iff.mpr ((mem X).mpr hX)))
  · intro X
    rw [← mem, eq]
    exact T.starProjection_apply_mem _
  · intro X Y hy
    rw [← inner_vec, map_sub, eq]
    exact T.starProjection_inner_eq_zero _ _ ((mem Y).mpr hy)

private theorem unique_op {S : Submodule ℝ (RMat m n)} {P}
    (hP : IsOrthProjectionOperator S P) (X Y : RMat m n) (hy : Y ∈ S)
    (he : ∀ Z ∈ S, Audit.A10219s59.frob (X - Y) Z = 0) : P X = Y := by
  let T := S.map asVec.toLinearMap
  have hm (W : RMat m n) (hw : W ∈ S)
      (e : ∀ Z ∈ S, Audit.A10219s59.frob (X - W) Z = 0) :
      T.starProjection (asVec X) = asVec W := by
    apply T.eq_starProjection_of_mem_of_inner_eq_zero ⟨W,hw,rfl⟩
    rintro _ ⟨Z,hZ,rfl⟩
    change inner ℝ (asVec X - asVec W) (asVec Z) = 0
    rw [← map_sub]
    exact (inner_vec (X-W) Z).trans (e Z hZ)
  exact asVec.injective ((hm _ (hP.2.1 X) (hP.2.2 X)).symm.trans (hm _ hy he))

private theorem frame_col (U : RMat n r) : OrthonormalFamily U.col ↔ frame U := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    exact h i j
  · intro h i j
    change (Uᵀ * U) i j = _
    rw [show Uᵀ * U = 1 from h, Matrix.one_apply]

private theorem mat_proj {U : RMat n r} (hu : frame U) :
    IsOrthProjectionMatrix (familySpan U.col) (proj U) := by
  unfold frame at hu
  rw [familySpan, ← Matrix.range_mulVecLin]
  refine ⟨?_,?_,?_,?_⟩
  · rw [proj, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  · rw [proj, transpose_mul, transpose_transpose]
  · rintro _ ⟨x,rfl⟩
    change proj U *ᵥ U *ᵥ x = U *ᵥ x
    rw [mulVec_mulVec, proj, Matrix.mul_assoc, hu, Matrix.mul_one]
  · intro x
    exact ⟨Uᵀ *ᵥ x, mulVec_mulVec x U Uᵀ⟩

private theorem unique_mat {U : RMat n r} (hu : frame U) {P : RMat n n}
    (hp : IsOrthProjectionMatrix (familySpan U.col) P) : P = proj U := by
  have eq {S : Submodule ℝ (Fin n → ℝ)} {A B : RMat n n}
      (ha : IsOrthProjectionMatrix S A) (hb : IsOrthProjectionMatrix S B) :
      A * B = B := by
    ext i j
    have h := ha.2.2.1 (B *ᵥ Pi.single j 1) (hb.2.2.2 _)
    rw [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h
    exact congrFun h i
  have ht := mat_proj hu
  have h := congrArg Matrix.transpose (eq hp ht)
  rw [transpose_mul, ht.2.1, hp.2.1, eq ht hp] at h
  exact h

private theorem mat_outer (A : RMat m r) (B : RMat r n) :
    A * B = ∑ i, Audit.A10219s59.outer (A.col i) (B i) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  rfl

private theorem space_eq (U : RMat m r) (V : RMat n r) (X : RMat m n) :
    X ∈ spaceT U.col V.col ↔ tangent U V X := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem A ha =>
      rcases ha with ⟨k,x,rfl⟩ | ⟨k,y,rfl⟩
      · refine ⟨Matrix.of (fun i j => if i = k then x j else 0), 0, ?_⟩
        ext i j
        simp [Matrix.mul_apply, mul_ite, Audit.A10219s59.outer, Matrix.col]
      · refine ⟨0, Matrix.of (fun i j => if j = k then y i else 0), ?_⟩
        ext i j
        simp [Matrix.mul_apply, ite_mul, Audit.A10219s59.outer, Matrix.col]
    | zero => exact ⟨0,0,by simp⟩
    | add A B _ _ ha hb =>
      obtain ⟨C,D,rfl⟩ := ha
      obtain ⟨E,F,rfl⟩ := hb
      exact ⟨C+E,D+F,by rw [Matrix.mul_add, Matrix.add_mul]; abel⟩
    | smul a A _ ha =>
      obtain ⟨C,D,rfl⟩ := ha
      exact ⟨a • C,a • D,by rw [smul_add, Matrix.mul_smul, Matrix.smul_mul]⟩
  · rintro ⟨B,A,rfl⟩
    rw [mat_outer, mat_outer A]
    apply Submodule.add_mem
    · exact Submodule.sum_mem _ (fun k _ => Submodule.subset_span (Or.inl ⟨k, B k, rfl⟩))
    · exact Submodule.sum_mem _ (fun k _ => Submodule.subset_span (Or.inr ⟨k, A.col k, rfl⟩))

private theorem frob_outer (x u : Fin m → ℝ) (y v : Fin n → ℝ) :
    Audit.A10219s59.frob (Audit.A10219s59.outer u v) (Audit.A10219s59.outer x y) =
    vecDot x u * vecDot y v := by
  unfold Audit.A10219s59.frob vecDot
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold Audit.A10219s59.outer
  ring

private theorem perp_orth {u : Fin r → Fin m → ℝ} {v : Fin r → Fin n → ℝ}
    {X Y : RMat m n} (hx : X ∈ spaceT u v) (hy : Y ∈ spaceTperp u v) :
    Audit.A10219s59.frob X Y = 0 := by
  induction hy using Submodule.span_induction with
  | mem B hb =>
    obtain ⟨x,y,hx',hy',rfl⟩ := hb
    induction hx using Submodule.span_induction with
    | mem A ha =>
      rcases ha with ⟨k,b,rfl⟩ | ⟨k,a,rfl⟩
      · rw [frob_outer, hx' (u k) (Submodule.subset_span (Set.mem_range_self k)), zero_mul]
      · rw [frob_outer, hy' (v k) (Submodule.subset_span (Set.mem_range_self k)), mul_zero]
    | zero => simp [Audit.A10219s59.frob]
    | add A B _ _ hA hB =>
      rw [← inner_vec, map_add, inner_add_left, inner_vec, inner_vec, hA, hB, add_zero]
    | smul a A _ hA =>
      rw [← inner_vec, map_smul, real_inner_smul_left, inner_vec, hA, mul_zero]
  | zero => simp [Audit.A10219s59.frob]
  | add A B _ _ hA hB =>
    rw [← inner_vec, map_add, inner_add_right, inner_vec, inner_vec, hA, hB, add_zero]
  | smul a A _ hA =>
    rw [← inner_vec, map_smul, real_inner_smul_right, inner_vec, hA, mul_zero]

private theorem null_orth {U : RMat m r} {B : RMat m n} (hB : Uᵀ * B = 0) (j : Fin n) :
    IsOrthTo (familySpan U.col) (B.col j) := by
  unfold IsOrthTo familySpan
  rw [← range_mulVecLin]
  rintro _ ⟨x,rfl⟩
  change B.col j ⬝ᵥ U *ᵥ x = 0
  have h : Uᵀ *ᵥ B.col j = 0 := by
    rw [← mulVec_single_one, mulVec_mulVec, hB, zero_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]

private theorem perp_mem {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V)
    (X : RMat m n) :
    (1 - proj U) * X * (1 - proj V) ∈ spaceTperp U.col V.col := by
  have left {d : ℕ} {W : RMat d r} (hw : frame W) : Wᵀ * (1 - proj W) = 0 := by
    unfold frame at hw
    rw [Matrix.mul_sub, Matrix.mul_one, proj, ← Matrix.mul_assoc, hw, Matrix.one_mul, sub_self]
  have right : (1 - proj V)ᵀ = 1 - proj V := by
    rw [transpose_sub, transpose_one, (mat_proj hv).2.1]
  rw [mat_outer]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.subset_span
  refine ⟨_,_, null_orth (U := U) (B := (1 - proj U) * X) ?_ k,
    null_orth (U := V) (B := (1 - proj V)ᵀ) ?_ k, rfl⟩
  · rw [← Matrix.mul_assoc, left hu, Matrix.zero_mul]
  · rw [right, left hv]

theorem solution : Audit.A10219.claim_59 ↔ Audit.A10219s59.claim_1 := by
  constructor
  · intro h m n r X₀ σ u v hs P Q T C hp hq ht hc X
    let U : RMat m r := Matrix.of fun i k => u k i
    let V : RMat n r := Matrix.of fun j k => v k j
    have hu := (frame_col U).mp hs.1
    have hv := (frame_col V).mp hs.2.1
    have hP := unique_mat hu hp
    have hQ := unique_mat hv hq
    obtain ⟨h1,h2,h3⟩ := h m n r U V hu hv X
    have hin := (space_eq U V _).mpr h1
    have hT : T X = tangentProj U V X :=
      unique_op ht X _ hin (fun Y hy => h2 Y ((space_eq U V Y).mp hy))
    have hC : C X = X - tangentProj U V X := by
      apply unique_op hc
      · rw [h3]
        exact perp_mem hu hv X
      · intro Y hy
        rw [sub_sub_cancel]
        exact perp_orth hin hy
    rw [hP,hQ]
    exact ⟨hT,hC.trans (congrArg (fun Z => X - Z) hT.symm), hC.trans h3⟩
  · intro h m n r U V hu hv X
    obtain ⟨T,ht⟩ := orth_op (spaceT U.col V.col)
    obtain ⟨C,hc⟩ := orth_op (spaceTperp U.col V.col)
    let Y := ∑ i, (1 : ℝ) • Audit.A10219s59.outer (U.col i) (V.col i)
    have hs : IsReducedSVD Y (fun _ => 1) U.col V.col :=
      ⟨(frame_col U).mpr hu, (frame_col V).mpr hv, fun _ => zero_lt_one, rfl⟩
    obtain ⟨hT, hC, he⟩ := h m n r Y _ U.col V.col hs (proj U) (proj V) T C
      (mat_proj hu) (mat_proj hv) ht hc X
    change T X = tangentProj U V X at hT
    change C X = X - T X at hC
    rw [← hT]
    exact ⟨(space_eq U V _).mp (ht.2.1 X),fun Z hz => ht.2.2 X Z ((space_eq U V Z).mpr hz),
       hC.symm.trans he⟩

end Sub.S10219s59
