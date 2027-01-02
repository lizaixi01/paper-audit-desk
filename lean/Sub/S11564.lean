import Audit.A11509
import Audit.A11509s1
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11564

open Matrix BigOperators
open scoped RealInnerProductSpace
open Audit.A11509

/-- Read off the fitted value in a one-column, unpenalized lasso with
    positive split coordinate 1. The active face contains the optimizer,
    so the projected design has full range whenever the column is nonzero. -/
private lemma scalar_fit (h : Audit.A11509.claim_1) (u y : ℝ) (hu : 0 < u)
    (hmin : ∀ t : ℝ, (y - u) ^ 2 ≤ (y - t * u) ^ 2) : u = y := by
  let a : HxV 1 := fun _ => 1
  let b : HxV 1 := 0
  let T : HxM 1 := 0
  let U : Fin 1 → ℝ := fun _ => u
  let Z : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let x := hxLift a b T
  let X := hxX U Z
  let S := hqFace (hxD 1) (hxL 1) x
  let B := X.comp (hqP S)
  have hfit : ∀ (v w : HxV 1) (R : HxM 1), hxFit U Z v w R = (v 0 - w 0) * u := by
    intros; simp [hxFit, U, Z]
  have hm : hxMin U Z 0 y a b T := by
    refine ⟨by simp [hxFeas, a, b, T], fun v w R _ => ?_⟩
    simpa [hxCost, hfit, a, b, Real.norm_eq_abs, sq_abs] using
      div_le_div_of_nonneg_right (hmin (v 0 - w 0)) (show (0:ℝ) ≤ 2 by norm_num)
  have hx : x ∈ S := by
    have hf := hxLiftFeas hm.1
    exact ⟨hf.2, fun i hi => le_antisymm (le_of_not_gt hi) (hf.1 i)⟩
  have hxfit : X x = u := by
    change hxFit U Z (hxA x) (hxB x) (hxT x) = u
    simp [hfit, x, hxLiftA, hxLiftB, a, b]
  have hBx : B x = u := by
    have hp : hqP S x = x := Submodule.starProjection_eq_self_iff.mpr hx
    rw [show B x = X (hqP S x) from rfl, hp, hxfit]
  have hy : y ∈ B.range := by
    refine ⟨(y/u) • x, ?_⟩
    rw [map_smul, hBx, smul_eq_mul, div_mul_cancel₀ _ hu.ne']
  obtain ⟨r, hr, he, _⟩ := (h 1 ℝ U Z 0 y le_rfl).2 a b T hm
  have hw : hxW 1 0 = 0 := by
    ext i
    change Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun _ : Fin 1 × Fin 1 => (0:ℝ)/2) i.2 = 0
    cases i.2 <;> simp
  change x = hqPinv B (y - hqPinv ((hqP S).comp X.adjoint) (hxW 1 0)) + r at he
  rw [hw, map_zero, sub_zero] at he
  have hBr : B r = 0 := by
    have hp : hqP S r = r := Submodule.starProjection_eq_self_iff.mpr hr.2
    rw [show B r = X (hqP S r) from rfl, hp]; exact hr.1
  calc
    u = B x := hBx.symm
    _ = B (hqPinv B y + r) := congrArg B he
    _ = y := by rw [map_add, hBr, add_zero, hqApplyPinv, Submodule.starProjection_eq_self_iff.mpr hy]

/-- On a feasible line the loss increment is a quadratic. Add t²/2 to
make the scalar column nonzero even in null directions. Convex scaling
extends local optimality to all t, so the scalar representation applies. -/
private lemma face_stationarity (h : Audit.A11509.claim_1) (α β ε : ℝ)
    (hβ : 0 ≤ β) (hε : 0 < ε)
    (hlocal : ∀ t : ℝ, |t| ≤ ε → 0 ≤ t * α + (1 / 2 : ℝ) * t ^ 2 * β) : α = 0 := by
  let u := β + 1
  have hu : 0 < u := by unfold u; linarith
  have hglobal : ∀ t : ℝ, 0 ≤ t * α + (1 / 2 : ℝ) * t ^ 2 * u := by
    intro t
    let s := min 1 (ε / (|t| + 1))
    have hs : 0 < s := lt_min zero_lt_one (div_pos hε (by positivity))
    have hs1 : s ≤ 1 := min_le_left _ _
    have hle : s * (|t| + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have ht : |s*t| ≤ ε := by rw [abs_mul, abs_of_pos hs]; linarith
    apply nonneg_of_mul_nonneg_right _ hs
    have hb : 0 ≤ u - s * β := by unfold u; nlinarith
    linarith only [hlocal _ ht, mul_nonneg (mul_nonneg hs.le (sq_nonneg t)) hb]
  have he := scalar_fit h u (u - α) hu (by
    intro t
    linarith only [mul_nonneg hu.le (hglobal (t - 1))])
  linarith

private lemma dot_comm {m : ℕ} (u v : Fin m → ℝ) :
    Audit.A11509s1.dot u v = Audit.A11509s1.dot v u := by
  unfold Audit.A11509s1.dot
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma dot_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (u : Fin a → ℝ) (v : Fin b → ℝ) :
    Audit.A11509s1.dot u (M.mulVec v) = Audit.A11509s1.dot (Mᵀ.mulVec u) v := by
  unfold Audit.A11509s1.dot
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma sqNorm_eq_dot {n : ℕ} (v : Fin n → ℝ) :
    Audit.A11509s1.sqNorm v = Audit.A11509s1.dot v v := by
  unfold Audit.A11509s1.sqNorm Audit.A11509s1.dot
  refine Finset.sum_congr rfl fun _ _ => sq _

private lemma sqNorm_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    Audit.A11509s1.sqNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hle : (v i) ^ 2 ≤ Audit.A11509s1.sqNorm v :=
      Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h0 : (v i) ^ 2 = 0 := le_antisymm (hle.trans_eq h) (sq_nonneg _)
    exact sq_eq_zero_iff.mp h0
  · rintro rfl; simp [Audit.A11509s1.sqNorm]

/-- Apply the split representation on every direction of the active face,
then assemble the matrix representation using the two supplied pseudoinverses. -/
private lemma orig_implies_s1 (h : Audit.A11509.claim_1) : Audit.A11509s1.claim_1 := by
  intro n m r s Xtilde y w D L φhat hsol A K P XP_pinv PXt_pinv hP hXP hPXt
  obtain ⟨⟨hD_nn, hL_eq⟩, hmin⟩ := hsol
  obtain ⟨hP_sym, hP_idem, hP_mem, hP_fix⟩ := hP
  obtain ⟨hXP1, hXP2, hXP3, hXP4⟩ := hXP
  obtain ⟨hPXt1, hPXt2, hPXt3, hPXt4⟩ := hPXt
  have hφ_K : φhat ∈ K := by
    refine ⟨hL_eq, fun i hi => ?_⟩
    have hle : D.mulVec φhat i ≤ 0 := not_lt.mp hi
    exact le_antisymm hle (hD_nn i)
  have hopt : ∀ v ∈ K, Audit.A11509s1.dot (w - Xtildeᵀ.mulVec (y - Xtilde.mulVec φhat)) v = 0 := by
    intro v hv
    set α : ℝ := Audit.A11509s1.dot (w - Xtildeᵀ.mulVec (y - Xtilde.mulVec φhat)) v
    set β : ℝ := Audit.A11509s1.sqNorm (Xtilde.mulVec v)
    have hβ_nn : 0 ≤ β := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfeas_small : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → Audit.A11509s1.IsFeasible D L (φhat + t • v) := by
      let S : Finset (Fin r) := Finset.univ.filter (fun i => 0 < D.mulVec φhat i)
      by_cases hS : S.Nonempty
      · set ε : ℝ := S.inf' hS (fun i => D.mulVec φhat i / (|D.mulVec v i| + 1))
        have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS).mpr fun i hi =>
          div_pos (Finset.mem_filter.mp hi).2 (by positivity)
        refine ⟨ε, hε_pos, fun t ht => ⟨fun i => ?_, ?_⟩⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hi : 0 < D.mulVec φhat i
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            have hle : ε ≤ D.mulVec φhat i / (|D.mulVec v i| + 1) :=
              Finset.inf'_le (fun j => D.mulVec φhat j / (|D.mulVec v j| + 1)) hiS
            have ht1 : |t| * (|D.mulVec v i| + 1) ≤ D.mulVec φhat i :=
              (le_div_iff₀ (by positivity)).mp (ht.trans hle)
            have h2 : -(t * D.mulVec v i) ≤ |t| * |D.mulVec v i| :=
              (neg_le_abs _).trans_eq (abs_mul _ _)
            nlinarith [abs_nonneg t]
          · rw [hv.2 i hi, mul_zero, add_zero]; exact hD_nn i
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hL_eq, hv.1, smul_zero, add_zero]
      · refine ⟨1, zero_lt_one, fun t _ => ⟨fun i => ?_, ?_⟩⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hi : ¬ (0 < D.mulVec φhat i) := fun hpos =>
            hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
          rw [hv.2 i hi, mul_zero, add_zero]; exact hD_nn i
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hL_eq, hv.1, smul_zero, add_zero]
    obtain ⟨ε, hε_pos, hfeas⟩ := hfeas_small
    have hquad : ∀ t : ℝ,
        Audit.A11509s1.qpObj Xtilde y w (φhat + t • v) -
          Audit.A11509s1.qpObj Xtilde y w φhat =
        t * α + (1 / 2 : ℝ) * t ^ 2 * β := fun t => by
      unfold Audit.A11509s1.qpObj
      have hsub : y - Xtilde.mulVec (φhat + t • v) =
          (y - Xtilde.mulVec φhat) - t • (Xtilde.mulVec v) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, sub_add_eq_sub_sub]
      rw [hsub]
      have hsq : Audit.A11509s1.sqNorm ((y - Xtilde.mulVec φhat) - t • Xtilde.mulVec v) =
          Audit.A11509s1.sqNorm (y - Xtilde.mulVec φhat) -
          2 * t * Audit.A11509s1.dot (y - Xtilde.mulVec φhat) (Xtilde.mulVec v) +
          t ^ 2 * β := by
        unfold β Audit.A11509s1.sqNorm Audit.A11509s1.dot
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hdot_w : Audit.A11509s1.dot w (φhat + t • v) =
          Audit.A11509s1.dot w φhat + t * Audit.A11509s1.dot w v := by
        unfold Audit.A11509s1.dot
        have h1 : ∀ j, w j * (φhat + t • v) j = w j * φhat j + t * (w j * v j) := fun j => by
          change w j * (φhat j + t * v j) = _; ring
        simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hα_eq : α = Audit.A11509s1.dot w v -
          Audit.A11509s1.dot (y - Xtilde.mulVec φhat) (Xtilde.mulVec v) := by
        unfold α
        rw [dot_mulVec]
        unfold Audit.A11509s1.dot
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hsq, hdot_w, hα_eq]; ring
    apply face_stationarity h α β ε hβ_nn hε_pos
    intro t ht
    rw [← hquad t]
    exact sub_nonneg.mpr (hmin _ (hfeas t ht))
  let rVec : Fin n → ℝ := y - Xtilde.mulVec φhat
  have hPw : P.mulVec w = (P * Xtildeᵀ).mulVec rVec := by
    have hzero : P.mulVec (w - Xtildeᵀ.mulVec rVec) = 0 := by
      rw [← sqNorm_eq_zero_iff, sqNorm_eq_dot, dot_mulVec, hP_sym, Matrix.mulVec_mulVec, hP_idem,
        dot_comm]
      exact hopt (P.mulVec (w - Xtildeᵀ.mulVec rVec)) (hP_mem _)
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec] at hzero
    exact sub_eq_zero.mp hzero
  set M := P * Xtildeᵀ
  set A_mat := Xtilde * P
  have hAt : A_matᵀ = M := by dsimp [A_mat, M]; rw [Matrix.transpose_mul, hP_sym]
  have hPM : P * M = M := by dsimp [M]; rw [← Matrix.mul_assoc, hP_idem]
  have hMQP : M * PXt_pinv * P = M * PXt_pinv := by
    have h1 : P * (M * PXt_pinv) = M * PXt_pinv := by rw [← Matrix.mul_assoc, hPM]
    calc M * PXt_pinv * P = (M * PXt_pinv)ᵀ * Pᵀ := by rw [hPXt3, hP_sym]
      _ = (P * (M * PXt_pinv))ᵀ := (Matrix.transpose_mul P (M * PXt_pinv)).symm
      _ = (M * PXt_pinv)ᵀ := by rw [h1]
      _ = M * PXt_pinv := hPXt3
  have hMQw : M.mulVec (PXt_pinv.mulVec w) = P.mulVec w := by
    calc M.mulVec (PXt_pinv.mulVec w) = (M * PXt_pinv).mulVec w := Matrix.mulVec_mulVec _ _ _
      _ = (M * PXt_pinv * P).mulVec w := by rw [hMQP]
      _ = (M * PXt_pinv).mulVec (P.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (M * PXt_pinv).mulVec (M.mulVec rVec) := by rw [hPw]
      _ = (M * PXt_pinv * M).mulVec rVec := Matrix.mulVec_mulVec _ _ _
      _ = M.mulVec rVec := by rw [hPXt1]
      _ = P.mulVec w := hPw.symm
  have hA_eq : A_mat * P = A_mat := by dsimp [A_mat]; rw [Matrix.mul_assoc, hP_idem]
  have hP_XP : P * XP_pinv = XP_pinv := by
    have h1 : XP_pinv * A_mat * P = XP_pinv * A_mat := by rw [Matrix.mul_assoc, hA_eq]
    have h2 : P * (XP_pinv * A_mat) = XP_pinv * A_mat := by
      calc P * (XP_pinv * A_mat) = Pᵀ * (XP_pinv * A_mat)ᵀ := by rw [hP_sym, hXP4]
        _ = (XP_pinv * A_mat * P)ᵀ := (Matrix.transpose_mul (XP_pinv * A_mat) P).symm
        _ = (XP_pinv * A_mat)ᵀ := by rw [h1]
        _ = XP_pinv * A_mat := hXP4
    calc P * XP_pinv = P * (XP_pinv * A_mat * XP_pinv) := by rw [hXP2]
      _ = P * (XP_pinv * A_mat) * XP_pinv := (Matrix.mul_assoc P (XP_pinv * A_mat) XP_pinv).symm
      _ = XP_pinv * A_mat * XP_pinv := by rw [h2]
      _ = XP_pinv := hXP2
  have hAtAB : A_matᵀ * A_mat * XP_pinv = A_matᵀ := by
    calc A_matᵀ * A_mat * XP_pinv = A_matᵀ * (A_mat * XP_pinv) := Matrix.mul_assoc _ _ _
      _ = A_matᵀ * (A_mat * XP_pinv)ᵀ := by rw [hXP3]
      _ = (A_mat * XP_pinv * A_mat)ᵀ := (Matrix.transpose_mul (A_mat * XP_pinv) A_mat).symm
      _ = A_matᵀ := by rw [hXP1]
  let c : Fin m → ℝ := XP_pinv.mulVec (y - PXt_pinv.mulVec w)
  have hc_K : c ∈ K := by
    have hPc : P.mulVec c = c := by dsimp [c]; rw [Matrix.mulVec_mulVec, hP_XP]
    rw [← hPc]; exact hP_mem c
  have hAc_eq : A_mat.mulVec c = A_mat.mulVec φhat := by
    have hAt_eq : A_matᵀ.mulVec (A_mat.mulVec (c - φhat)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero]
      have hlhs : A_matᵀ.mulVec (A_mat.mulVec c) = M.mulVec (y - PXt_pinv.mulVec w) := by
        dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAtAB, hAt]
      rw [hlhs, Matrix.mulVec_sub, hMQw, hPw]
      dsimp [rVec, A_mat]
      rw [Matrix.mulVec_sub, ← hAt]
      have hPφ : P.mulVec φhat = φhat := hP_fix φhat hφ_K
      have hAφ : (Xtilde * P).mulVec φhat = Xtilde.mulVec φhat := by rw [← Matrix.mulVec_mulVec, hPφ]
      rw [hAφ, hAt]; abel
    have hsq0 : Audit.A11509s1.sqNorm (A_mat.mulVec (c - φhat)) = 0 := by
      rw [sqNorm_eq_dot, dot_mulVec, hAt_eq]
      unfold Audit.A11509s1.dot; simp
    have hsub0 : A_mat.mulVec (c - φhat) = 0 := (sqNorm_eq_zero_iff _).mp hsq0
    rw [Matrix.mulVec_sub] at hsub0
    exact sub_eq_zero.mp hsub0
  let b : Fin m → ℝ := φhat - c
  have hb_K : b ∈ K := K.sub_mem hφ_K hc_K
  have hb_null : b ∈ Audit.A11509s1.matNull Xtilde := by
    change Xtilde.mulVec b = 0
    have hPb : P.mulVec b = b := hP_fix b hb_K
    calc Xtilde.mulVec b = Xtilde.mulVec (P.mulVec b) := by rw [hPb]
      _ = A_mat.mulVec (φhat - c) := Matrix.mulVec_mulVec _ _ _
      _ = A_mat.mulVec φhat - A_mat.mulVec c := Matrix.mulVec_sub _ _ _
      _ = 0 := sub_eq_zero.mpr hAc_eq.symm
  refine ⟨b, ⟨hb_null, hb_K⟩, ?_, ?_⟩
  · change φhat = c + (φhat - c); abel
  · intro i hi
    have heq : c + b = φhat := by dsimp [b]; abel
    change 0 < D.mulVec (c + b) i
    rw [heq]; exact hi

/-- Helper: express an inner-product linear map in orthonormal bases as a real matrix. -/
private noncomputable def onbMat {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m n : ℕ}
    (bE : OrthonormalBasis (Fin m) ℝ E) (bF : OrthonormalBasis (Fin n) ℝ F)
    (T : E →ₗ[ℝ] F) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => ⟪bF i, T (bE j)⟫

private lemma onbMat_mulVec {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m n : ℕ}
    (bE : OrthonormalBasis (Fin m) ℝ E) (bF : OrthonormalBasis (Fin n) ℝ F)
    (T : E →ₗ[ℝ] F) (x : E) :
    (onbMat bE bF T).mulVec (fun j => ⟪bE j, x⟫) = fun i => ⟪bF i, T x⟫ := by
  funext i
  simp only [Matrix.mulVec, dotProduct, onbMat]
  conv_rhs => rw [← bE.sum_repr' x]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right]; ring

private lemma onbMat_comp {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {m n k : ℕ}
    (bE : OrthonormalBasis (Fin m) ℝ E) (bF : OrthonormalBasis (Fin n) ℝ F)
    (bG : OrthonormalBasis (Fin k) ℝ G)
    (T : F →ₗ[ℝ] G) (S : E →ₗ[ℝ] F) :
    onbMat bE bG (T.comp S) = onbMat bF bG T * onbMat bE bF S := by
  ext i j
  rw [Matrix.mul_apply]
  have h := congrFun (onbMat_mulVec bF bG T (S (bE j))) i
  simpa [Matrix.mulVec, dotProduct, onbMat] using h.symm

private lemma onbMat_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {m n : ℕ} (bE : OrthonormalBasis (Fin m) ℝ E) (bF : OrthonormalBasis (Fin n) ℝ F)
    (T : E →ₗ[ℝ] F) :
    onbMat bF bE T.adjoint = (onbMat bE bF T)ᵀ := by
  ext j i
  simp only [onbMat, Matrix.transpose_apply, LinearMap.adjoint_inner_right, real_inner_comm]

private lemma onbMat_hqPinv_mp {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {m n : ℕ} (bE : OrthonormalBasis (Fin m) ℝ E) (bF : OrthonormalBasis (Fin n) ℝ F)
    (A : E →ₗ[ℝ] F) :
    Audit.A11509s1.IsMoorePenrose (onbMat bE bF A) (onbMat bF bE (Audit.A11509.hqPinv A)) := by
  set Q := Audit.A11509.hqPinv A
  have hAQ : A.comp Q = A.range.starProjection.toLinearMap := by
    ext y; exact Audit.A11509.hqApplyPinv A y
  have hQA : Q.comp A = (A.kerᗮ).starProjection.toLinearMap := by
    ext x; exact Audit.A11509.hqPinvApply A x
  have h1 : (A.comp Q).comp A = A := by
    ext x
    change A (Q (A x)) = A x
    rw [Audit.A11509.hqApplyPinv]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have h2 : (Q.comp A).comp Q = Q := by
    ext y
    change Q (A (Q y)) = Q y
    rw [Audit.A11509.hqPinvApply]
    exact Submodule.starProjection_eq_self_iff.mpr (Audit.A11509.hqPinv_mem A y)
  have h3 : (A.comp Q).adjoint = A.comp Q := by
    rw [hAQ]; exact A.range.starProjection_isSymmetric.adjoint_eq
  have h4 : (Q.comp A).adjoint = Q.comp A := by
    rw [hQA]; exact (A.kerᗮ).starProjection_isSymmetric.adjoint_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← onbMat_comp bF bE bF A Q, ← onbMat_comp bE bF bF (A.comp Q) A, h1]
  · rw [← onbMat_comp bE bF bE Q A, ← onbMat_comp bF bE bE (Q.comp A) Q, h2]
  · rw [← onbMat_comp bF bE bF A Q, ← onbMat_adjoint bF bF (A.comp Q), h3]
  · rw [← onbMat_comp bE bF bE Q A, ← onbMat_adjoint bE bE (Q.comp A), h4]

/-- Backward direction: structurally deduce Audit.A11509.claim_1 directly from hs1 : Audit.A11509s1.claim_1
by translating hxX, hxD, hxL, hqP, hqPinv into orthonormal basis matrices and invoking hs1. -/
private lemma s1_implies_orig (hs1 : Audit.A11509s1.claim_1) : Audit.A11509.claim_1 := by
  intro p F _ _ _ U Z l y hl
  -- First prove the split representation for any split minimizer x via hs1
  have hrep : ∀ x : Audit.A11509.HxC p,
      Audit.A11509.hqMin (Audit.A11509.hxX U Z) (Audit.A11509.hxD p) (Audit.A11509.hxL p)
        (Audit.A11509.hxW p l) y x →
      let X := Audit.A11509.hxX U Z
      let D := Audit.A11509.hxD p
      let L := Audit.A11509.hxL p
      let S := Audit.A11509.hqFace D L x
      let c := Audit.A11509.hqPinv (X.comp (Audit.A11509.hqP S))
        (y - Audit.A11509.hqPinv ((Audit.A11509.hqP S).comp X.adjoint) (Audit.A11509.hxW p l))
      ∃ r : Audit.A11509.HxC p, r ∈ X.ker ⊓ S ∧ x = c + r ∧
        ∀ i ∈ Audit.A11509.hqActive D x, 0 < D (c + r) i := by
    intro x hx
    let X := Audit.A11509.hxX U Z
    let D := Audit.A11509.hxD p
    let L := Audit.A11509.hxL p
    let w := Audit.A11509.hxW p l
    let S := Audit.A11509.hqFace D L x
    -- Choose finite indices and orthonormal bases for F, HxC p, HxJ p, HxK p
    let n := Module.finrank ℝ F
    let bF : OrthonormalBasis (Fin n) ℝ F := stdOrthonormalBasis ℝ F
    let eI : Fin (Fintype.card (Audit.A11509.HxI p)) ≃ Audit.A11509.HxI p :=
      (Fintype.equivFin (Audit.A11509.HxI p)).symm
    let bE : OrthonormalBasis (Fin (Fintype.card (Audit.A11509.HxI p))) ℝ (Audit.A11509.HxC p) :=
      (EuclideanSpace.basisFun (Audit.A11509.HxI p) ℝ).reindex eI.symm
    let eJ : Fin (Fintype.card (Audit.A11509.HxJ p)) ≃ Audit.A11509.HxJ p :=
      (Fintype.equivFin (Audit.A11509.HxJ p)).symm
    let eK : Fin (Fintype.card ((Fin p × Fin p) ⊕ (Bool × Fin p))) ≃
        ((Fin p × Fin p) ⊕ (Bool × Fin p)) :=
      (Fintype.equivFin _).symm
    let m := Fintype.card (Audit.A11509.HxI p)
    let r := Fintype.card (Audit.A11509.HxJ p)
    let s := Fintype.card ((Fin p × Fin p) ⊕ (Bool × Fin p))
    -- Coordinate maps
    let toE : (Fin m → ℝ) → Audit.A11509.HxC p := fun v => ∑ j : Fin m, v j • bE j
    let ofE : Audit.A11509.HxC p → (Fin m → ℝ) := fun z j => ⟪bE j, z⟫
    let ofF : F → (Fin n → ℝ) := fun z i => ⟪bF i, z⟫
    have hto_of : ∀ z, toE (ofE z) = z := fun z => bE.sum_repr' z
    have hof_to : ∀ v, ofE (toE v) = v := fun v => by
      funext j
      simp only [ofE, toE, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single j]
      · simp [bE.orthonormal.1]
      · intro k _ hk; simp [bE.orthonormal.2 (Ne.symm hk)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hnormF : ∀ z : F, Audit.A11509s1.sqNorm (ofF z) = ‖z‖ ^ 2 := fun z => by
      unfold Audit.A11509s1.sqNorm
      have h := bF.sum_sq_inner_right z
      simpa [ofF, Real.norm_eq_abs, sq_abs] using h
    have hdotE : ∀ u v : Audit.A11509.HxC p, Audit.A11509s1.dot (ofE u) (ofE v) = ⟪u, v⟫ := fun u v => by
      unfold Audit.A11509s1.dot
      have h := bE.sum_inner_mul_inner u v
      simpa [ofE, real_inner_comm] using h
    -- Matrices representing X, D, L
    let Xmat : Matrix (Fin n) (Fin m) ℝ := onbMat bE bF X
    let Dmat : Matrix (Fin r) (Fin m) ℝ := fun i j => D (bE j) (eJ i)
    let Lmat : Matrix (Fin s) (Fin m) ℝ := fun i j =>
      Sum.elim (L (bE j)).1 (L (bE j)).2 (eK i)
    have hXmul : ∀ z, Xmat.mulVec (ofE z) = ofF (X z) := fun z => onbMat_mulVec bE bF X z
    have hDmul : ∀ z i, Dmat.mulVec (ofE z) i = D z (eJ i) := fun z i => by
      simp only [Matrix.mulVec, dotProduct, Dmat, ofE]
      conv_rhs => rw [← bE.sum_repr' z]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have hLmul : ∀ z, Lmat.mulVec (ofE z) = 0 ↔ L z = 0 := fun z => by
      have hcoord : ∀ i, Lmat.mulVec (ofE z) i = Sum.elim (L z).1 (L z).2 (eK i) := fun i => by
        simp only [Matrix.mulVec, dotProduct, Lmat, ofE]
        conv_rhs => rw [← bE.sum_repr' z]
        rw [map_sum]
        cases hki : eK i with
        | inl jk =>
          simp only [Sum.elim_inl, Prod.fst_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
        | inr sj =>
          simp only [Sum.elim_inr, Prod.snd_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      constructor
      · intro h0
        refine Prod.ext (funext fun jk => ?_) (funext fun sj => ?_)
        · have := hcoord (eK.symm (.inl jk))
          rw [congrFun h0 _, Equiv.apply_symm_apply] at this
          exact this.symm
        · have := hcoord (eK.symm (.inr sj))
          rw [congrFun h0 _, Equiv.apply_symm_apply] at this
          exact this.symm
      · intro h0
        funext i; rw [hcoord i, h0]
        cases eK i <;> rfl
    have hfeas_iff : ∀ v : Fin m → ℝ,
        Audit.A11509s1.IsFeasible Dmat Lmat v ↔ Audit.A11509.hqFeas D L (toE v) := fun v => by
      unfold Audit.A11509s1.IsFeasible Audit.A11509.hqFeas
      have hv : ofE (toE v) = v := hof_to v
      constructor
      · rintro ⟨hD, hL⟩
        refine ⟨fun j => ?_, (hLmul (toE v)).mp (by rw [hv]; exact hL)⟩
        have := hD (eJ.symm j)
        rw [← hv, hDmul, Equiv.apply_symm_apply] at this
        exact this
      · rintro ⟨hD, hL⟩
        refine ⟨fun i => ?_, by rw [← hv]; exact (hLmul (toE v)).mpr hL⟩
        rw [← hv, hDmul]; exact hD (eJ i)
    have hobj_eq : ∀ z,
        Audit.A11509s1.qpObj Xmat (ofF y) (ofE w) (ofE z) =
          Audit.A11509.hqCost X w y z := fun z => by
      unfold Audit.A11509s1.qpObj Audit.A11509.hqCost
      have hsub : ofF y - Xmat.mulVec (ofE z) = ofF (y - X z) := by
        rw [hXmul]; funext i; simp [ofF, inner_sub_right]
      rw [hsub, hnormF, hdotE]; ring
    have hsol_s1 : Audit.A11509s1.IsQPSolution Xmat (ofF y) (ofE w) Dmat Lmat (ofE x) := by
      refine ⟨(hfeas_iff (ofE x)).mpr (by rw [hto_of]; exact hx.1), fun v hv => ?_⟩
      rw [← hof_to v, hobj_eq, hobj_eq]
      exact hx.2 (toE v) ((hfeas_iff v).mp hv)
    -- Subspace K matches S via ofE / toE
    let Aset := Audit.A11509s1.activeSet Dmat (ofE x)
    let Ksub : Submodule ℝ (Fin m → ℝ) :=
      Audit.A11509s1.matNull Lmat ⊓ Audit.A11509s1.inactiveNull Dmat Aset
    have hK_iff : ∀ z, ofE z ∈ Ksub ↔ z ∈ S := fun z => by
      change (Lmat.mulVec (ofE z) = 0 ∧ ∀ i, i ∉ Aset → Dmat.mulVec (ofE z) i = 0) ↔
        (L z = 0 ∧ ∀ j, j ∉ Audit.A11509.hqActive D x → D z j = 0)
      rw [hLmul z]
      refine and_congr Iff.rfl ⟨fun h j hj => ?_, fun h i hi => ?_⟩
      · have h1 := h (eJ.symm j) (fun hmem => hj (by
          change 0 < Dmat.mulVec (ofE x) (eJ.symm j) at hmem
          rw [hDmul, Equiv.apply_symm_apply] at hmem; exact hmem))
        rw [hDmul, Equiv.apply_symm_apply] at h1; exact h1
      · rw [hDmul]
        exact h (eJ i) (fun hmem => hi (by change 0 < Dmat.mulVec (ofE x) i; rw [hDmul]; exact hmem))
    -- Matrices P, XP_pinv, PXt_pinv
    let Pmat : Matrix (Fin m) (Fin m) ℝ := onbMat bE bE (Audit.A11509.hqP S)
    let XP_pinv : Matrix (Fin m) (Fin n) ℝ :=
      onbMat bF bE (Audit.A11509.hqPinv (X.comp (Audit.A11509.hqP S)))
    let PXt_pinv : Matrix (Fin n) (Fin m) ℝ :=
      onbMat bE bF (Audit.A11509.hqPinv ((Audit.A11509.hqP S).comp X.adjoint))
    have hP_orth : Audit.A11509s1.IsOrthProj Ksub Pmat := by
      have hPsym : (Audit.A11509.hqP S).adjoint = Audit.A11509.hqP S :=
        S.starProjection_isSymmetric.adjoint_eq
      have hPidem : (Audit.A11509.hqP S).comp (Audit.A11509.hqP S) = Audit.A11509.hqP S :=
        LinearMap.ext fun z => Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem z)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← onbMat_adjoint bE bE (Audit.A11509.hqP S), hPsym]
      · rw [← onbMat_comp bE bE bE (Audit.A11509.hqP S) (Audit.A11509.hqP S), hPidem]
      · intro v
        rw [← hof_to v, onbMat_mulVec, hK_iff]
        exact S.starProjection_apply_mem (toE v)
      · intro v hv
        rw [← hof_to v] at hv ⊢
        rw [onbMat_mulVec]
        have hzS : toE v ∈ S := (hK_iff (toE v)).mp hv
        have hfix : Audit.A11509.hqP S (toE v) = toE v :=
          Submodule.starProjection_eq_self_iff.mpr hzS
        rw [hfix]
    have hXP_eq : Xmat * Pmat = onbMat bE bF (X.comp (Audit.A11509.hqP S)) :=
      (onbMat_comp bE bE bF X (Audit.A11509.hqP S)).symm
    have hPXt_eq : Pmat * Xmatᵀ = onbMat bF bE ((Audit.A11509.hqP S).comp X.adjoint) := by
      rw [← onbMat_adjoint bE bF X, ← onbMat_comp bF bE bE (Audit.A11509.hqP S) X.adjoint]
    have hXP_mp : Audit.A11509s1.IsMoorePenrose (Xmat * Pmat) XP_pinv := by
      rw [hXP_eq]; exact onbMat_hqPinv_mp bE bF _
    have hPXt_mp : Audit.A11509s1.IsMoorePenrose (Pmat * Xmatᵀ) PXt_pinv := by
      rw [hPXt_eq]; exact onbMat_hqPinv_mp bF bE _
    -- Invoke hs1!
    obtain ⟨bVec, ⟨hbNull, hbK⟩, hφ_eq, hact⟩ :=
      hs1 n m r s Xmat (ofF y) (ofE w) Dmat Lmat (ofE x) hsol_s1 Pmat XP_pinv PXt_pinv
        hP_orth hXP_mp hPXt_mp
    let rElem : Audit.A11509.HxC p := toE bVec
    let cElem : Audit.A11509.HxC p :=
      Audit.A11509.hqPinv (X.comp (Audit.A11509.hqP S))
        (y - Audit.A11509.hqPinv ((Audit.A11509.hqP S).comp X.adjoint) w)
    have hc_of : ofE cElem = XP_pinv.mulVec (ofF y - PXt_pinv.mulVec (ofE w)) := by
      have h1 : PXt_pinv.mulVec (ofE w) =
          ofF (Audit.A11509.hqPinv ((Audit.A11509.hqP S).comp X.adjoint) w) :=
        onbMat_mulVec bE bF _ w
      have h2 : ofF y - PXt_pinv.mulVec (ofE w) =
          ofF (y - Audit.A11509.hqPinv ((Audit.A11509.hqP S).comp X.adjoint) w) := by
        rw [h1]; funext i; simp [ofF, inner_sub_right]
      rw [h2, onbMat_mulVec bF bE _ _]
    have hx_eq : x = cElem + rElem := by
      have hof_eq : ofE x = ofE (cElem + rElem) := by
        rw [hφ_eq, ← hc_of, ← hof_to bVec]
        funext j; simp [ofE, rElem, inner_add_right]
      rw [← hto_of x, hof_eq, hto_of]
    have hr_ker : rElem ∈ X.ker := by
      rw [LinearMap.mem_ker]
      have hof0 : ofF (X rElem) = 0 := by
        rw [← hXmul, hof_to bVec]; exact hbNull
      have hnorm0 : ‖X rElem‖ ^ 2 = 0 := by
        rw [← hnormF, hof0]; simp [Audit.A11509s1.sqNorm]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hr_S : rElem ∈ S := (hK_iff rElem).mp (by rw [hof_to]; exact hbK)
    refine ⟨rElem, ⟨hr_ker, hr_S⟩, hx_eq, fun j hj => ?_⟩
    have hjA : eJ.symm j ∈ Aset := by
      change 0 < Dmat.mulVec (ofE x) (eJ.symm j)
      rw [hDmul, Equiv.apply_symm_apply]; exact hj
    have hpos := hact (eJ.symm j) hjA
    have hsum_of : XP_pinv.mulVec (ofF y - PXt_pinv.mulVec (ofE w)) + bVec = ofE (cElem + rElem) := by
      rw [← hc_of, ← hof_to bVec]; funext k; simp [ofE, rElem, inner_add_right]
    rw [hsum_of, hDmul, Equiv.apply_symm_apply] at hpos
    exact hpos
  exact ⟨fun x hx => hrep x hx,
    fun a b T hm => hrep (Audit.A11509.hxLift a b T) (Audit.A11509.hxMinimal hl hm)⟩

-- [REPAIR] SAFE_GENERALIZATION: The submitted second statement allows general
-- matrices and weights in (13), beyond the split design of Lemma 1 (L1799-1822).
-- Each active-face direction reduces to the one-column split model. Conversely,
-- the two split formulations are recovered by coordinates and the canonical lift.
theorem solution : Audit.A11509.claim_1 ↔ Audit.A11509s1.claim_1 :=
  ⟨orig_implies_s1, s1_implies_orig⟩

end Sub.S11564
