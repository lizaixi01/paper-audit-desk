import Mathlib
import Audit.A10219
import Audit.A10219s68

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s68

open Audit.A10219 Audit.A10219s68 Matrix

private def mat {n r : ℕ} (u : Fin r → Fin n → ℝ) : RMat n r := Matrix.of fun i k => u k i

private theorem ortho {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    orthonormal u ↔ frame (mat u) := by
  unfold orthonormal vecInner frame mat
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]

private theorem dimBound {n r : ℕ} (U : RMat n r) (h : frame U) : r ≤ n := by
  have hr := (Matrix.rank_mul_le_left Uᵀ U).trans (Matrix.rank_le_width Uᵀ)
  unfold frame at h
  rwa [h, Matrix.rank_one, Fintype.card_fin] at hr

private theorem colNorm {n r : ℕ} (U : RMat n r) (h : frame U) (i : Fin n) :
    ∑ j, (proj U j i)^2 = rowE U i := by
  have hP : (proj U)ᵀ * proj U = proj U := by
    unfold proj
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U]
    unfold frame at h
    rw [h,Matrix.one_mul]
  have hj : ((proj U)ᵀ * proj U) i i = proj U i i := congrArg (fun M => M i i) hP
  rw [Matrix.mul_apply] at hj
  simp only [Matrix.transpose_apply] at hj
  have hd : proj U i i = rowE U i := by
    simp only [proj,Matrix.mul_apply,Matrix.transpose_apply,rowE,sq]
  simpa only [sq] using hj.trans hd


private theorem onVec {n r : ℕ} (u : Fin r → Fin n → ℝ) (i k : Fin n) :
    projVec u (Audit.A10219s68.stdBasis n i) k = proj (mat u) k i := by
  simp [projVec,matVec,Audit.A10219s68.stdBasis,projMat,proj,mat,Matrix.mul_apply,Function.swap]

private theorem access {n r : ℕ} (u : Fin r → Fin n → ℝ) (a i : Fin n) :
    vecInner (Audit.A10219s68.stdBasis n a) (projVec u (Audit.A10219s68.stdBasis n i)) = proj (mat u) a i := by
  unfold vecInner
  simp only [onVec]
  simp [Audit.A10219s68.stdBasis]

private theorem coherence {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (u : Fin r → Fin n → ℝ)
    (hu : frame (mat u)) (μ : ℝ) :
    coherenceLe u μ ↔ ∀ i, rowE (mat u) i ≤ μ * r / n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < (r : ℝ) := by exact_mod_cast hr
  unfold coherenceLe vecInner
  apply forall_congr'
  intro i
  simp only [onVec,← sq,colNorm (mat u) hu]
  rw [div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm (n : ℝ),← le_div_iff₀ hp]

private theorem basisEntry {n m : ℕ} (i : Fin n) (j : Fin m) :
    Audit.A10219s68.outer (Audit.A10219s68.stdBasis n i) (Audit.A10219s68.stdBasis m j) = unitEntry i j := by
  ext k l
  by_cases hk : k = i <;> by_cases hl : l = j <;>
    simp [Audit.A10219s68.outer,Audit.A10219s68.stdBasis,unitEntry,ite_and,hk,hl]

private theorem extract {m n : ℕ} (X : RMat m n) (i : Fin m) (j : Fin n) :
    matInner X (unitEntry i j) = X i j := by
  simp [matInner,unitEntry,ite_and]

private theorem coeff {n m r : ℕ} (u : Fin r → Fin n → ℝ) (v : Fin r → Fin m → ℝ)
    (a : Fin n) (b : Fin m) (i : Fin n) (j : Fin m) :
    tangentCoeff u v a b i j = tangentProj (mat u) (mat v) (unitEntry i j) a b := by
  unfold tangentCoeff
  rw [basisEntry,basisEntry,extract]
  rfl

private theorem bounded {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    ∃ c : ℝ, ∀ μ ≥ c, coherenceLe u μ := by
  let f := fun i => (n:ℝ) / r *
    vecInner (projVec u (Audit.A10219s68.stdBasis n i)) (projVec u (Audit.A10219s68.stdBasis n i))
  refine ⟨sSup (Set.range f), ?_⟩
  intro μ hμ i
  exact (le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self i)).trans hμ

theorem solution : Audit.A10219.claim_68 ↔ Audit.A10219s68.claim_1 := by
  constructor
  · intro h n m r hn hm hr u v hu hv
    have fu := (ortho u).mp hu
    have fv := (ortho v).mp hv
    have key (μ : ℝ) (hμ : 0 < μ) (h1 : coherenceLe u μ) (h2 : coherenceLe v μ) :=
      h n m r (mat u) (mat v) μ hr (dimBound _ fu) (dimBound _ fv) fu fv hμ
        ⟨(coherence hn hr u fu μ).mp h1,(coherence hm hr v fv μ).mp h2⟩
    constructor
    · obtain ⟨c,hc⟩ := bounded u
      obtain ⟨d,hd⟩ := bounded v
      let M := max 1 (max c d)
      have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
      intro a b i j
      rw [coeff, tangentCoeffFormula,access,access]
      exact (key M hM (hc M ((le_max_left _ _).trans (le_max_right _ _)))
        (hd M ((le_max_right _ _).trans (le_max_right _ _))) i j a b).1
    · intro μ hμ h1 h2 a b i j
      rw [coeff]
      exact (key μ hμ h1 h2 i j a b).2
  · intro h n m r U V μ hr hrn hrm hu hv hμ h0 i j a b
    let u := fun k i => U i k
    let v := fun k j => V j k
    have hn := hr.trans_le hrn
    have hm := hr.trans_le hrm
    obtain ⟨he,hb⟩ := h n m r hn hm hr u v ((ortho u).mpr hu) ((ortho v).mpr hv)
    have e := he a b i j
    have q := hb μ hμ ((coherence hn hr u hu μ).mpr h0.1)
      ((coherence hm hr v hv μ).mpr h0.2) a b i j
    rw [coeff, tangentCoeffFormula,access,access] at e
    rw [coeff] at q
    exact ⟨e,q⟩

end Sub.S10219s68
