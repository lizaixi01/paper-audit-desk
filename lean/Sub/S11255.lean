import Audit.A10219
import Audit.A10219s76
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11255

open Audit.A10219 Audit.A10219s76 Matrix Finset
open scoped Matrix
variable {n : ℕ}

def cols76 (M : RMat n n) : Fin n → Fin n → ℝ := fun k i => M i k

theorem orth76 (M : RMat n n) : isOrthonormal (cols76 M) ↔ Mᵀ * M = 1 := by
  constructor
  · intro h
    ext k l
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact h k l
  · intro h k l
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,dotProductVec,cols76] using
      congrArg (fun Z : RMat n n => Z k l) h

theorem repr76 (U V : RMat n n) (d : Fin n → ℝ) :
    U * diagonal d * Vᵀ = ∑ k, d k • outerProd (cols76 U k) (cols76 V k) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  refine sum_congr rfl ?_
  intro k _
  rw [mul_diagonal,transpose_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [cols76,outerProd,of_apply]
  ring

theorem det76 (U : RMat n n) (h : Uᵀ * U = 1) : U.det ≠ 0 := by
  have hh := congrArg Matrix.det h
  rw [det_mul,det_transpose,det_one] at hh
  exact fun z => one_ne_zero (hh.symm.trans (by rw [z,zero_mul]))

theorem gram76 (L : RMat n n) :
    ∃ (V : RMat n n) (d : Fin n → ℝ),
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ (L * V)ᵀ * (L * V) = diagonal d ∧
      ∃ q : Equiv.Perm (Fin n), Antitone (d ∘ q) := by
  let G := Matrix.isHermitian_conjTranspose_mul_self L
  let V : RMat n n := G.eigenvectorUnitary.val
  have hV : Vᵀ * V = 1 ∧ V * Vᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial V]
    exact G.eigenvectorUnitary.property
  have hG : Lᵀ * L = V * diagonal G.eigenvalues * Vᵀ := by
    have h := G.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    calc
      Lᵀ * L = Lᴴ * L := congrArg (· * L) (Matrix.conjTranspose_eq_transpose_of_trivial L).symm
      _ = V * diagonal G.eigenvalues * Vᴴ := h
      _ = _ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial V]
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let q : Equiv.Perm (Fin n) := e.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  refine ⟨V,G.eigenvalues,hV.1,hV.2,?_,q,?_⟩
  rotate_left
  · intro i j hij
    simp only [Function.comp_apply, Matrix.IsHermitian.eigenvalues,q,Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact G.eigenvalues₀_antitone (show e i ≤ e j from hij)
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hG,
    Matrix.mul_assoc (V * _), hV.1, Matrix.mul_one, ← Matrix.mul_assoc, hV.1, Matrix.one_mul]



theorem left76 (L : RMat n n) (h : L.det ≠ 0) : isFullRankSVD L := by
  obtain ⟨V,d,hv,hv',hg,q,hq⟩ := gram76 L
  let W := L * V
  have hw : W.det ≠ 0 := by simpa only [W,det_mul] using mul_ne_zero h (det76 V hv)
  have hn : ∀ i, d i ≠ 0 := by
    intro i
    have hd : (diagonal d).det ≠ 0 := by rw [← hg,det_mul,det_transpose]; exact mul_ne_zero hw hw
    rw [det_diagonal] at hd
    exact prod_ne_zero_iff.mp hd i (mem_univ i)
  have hp (i : Fin n) : 0 < d i := by
    have hdi : 0 ≤ (Wᵀ * W) i i := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    unfold W at hdi
    rw [hg,diagonal_apply_eq] at hdi
    exact lt_of_le_of_ne hdi (hn i).symm
  let s := fun i => Real.sqrt (d i)
  let t := fun i => (s i)⁻¹
  have hs (i : Fin n) : 0 < s i := Real.sqrt_pos.mpr (hp i)
  have ht : diagonal t * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    rw [show (fun i => t i * s i) = (fun _ => 1) from funext (fun i => inv_mul_cancel₀ (hs i).ne'),diagonal_one]
  let U := W * diagonal t
  have hu : Uᵀ * U = 1 := by
    have hd : diagonal d = diagonal s * diagonal s := by
      rw [diagonal_mul_diagonal]
      exact congrArg diagonal (funext (fun i => (Real.mul_self_sqrt (hp i).le).symm))
    have hst : diagonal s * diagonal t = 1 := by
      simpa only [transpose_mul,diagonal_transpose,transpose_one] using congrArg Matrix.transpose ht
    unfold U W
    rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc _ (L*V)ᵀ,hg,hd,
      ← Matrix.mul_assoc,ht,Matrix.one_mul,hst]
  have orth (A : RMat n n) (ha : Aᵀ * A = 1) : isOrthonormal (cols76 A ∘ q) := by
    intro k l
    simpa only [Function.comp_apply, q.injective.eq_iff] using (orth76 A).mpr ha (q k) (q l)
  refine ⟨s ∘ q,cols76 U ∘ q,cols76 V ∘ q,orth U hu,orth V hv,?_,
    fun i => (hs (q i)).le,fun i => (hs (q i)).ne',?_⟩
  · exact fun _ _ hij => Real.sqrt_le_sqrt (hq hij)
  · rw [show L = U * diagonal s * Vᵀ by
          change L = (L * V * diagonal t) * diagonal s * Vᵀ
          rw [Matrix.mul_assoc _ (diagonal t),ht,Matrix.mul_one,Matrix.mul_assoc,hv',Matrix.mul_one],
        repr76]
    exact (Equiv.sum_comp q (fun k => s k • outerProd (cols76 U k) (cols76 V k))).symm

theorem right76 (L : RMat n n) (h : isFullRankSVD L) : L.det ≠ 0 := by
  obtain ⟨s,u,v,hu,hv,_,_,hs,he⟩ := h
  let U : RMat n n := Matrix.of (fun i k => u k i)
  let V : RMat n n := Matrix.of (fun i k => v k i)
  have du := det76 U ((orth76 U).mp hu)
  have dv := det76 V ((orth76 V).mp hv)
  have hrep : L = U * diagonal s * Vᵀ := he.trans (repr76 U V s).symm
  rw [hrep,det_mul,det_mul,det_diagonal,det_transpose]
  exact mul_ne_zero (mul_ne_zero du (prod_ne_zero_iff.mpr fun i _ => hs i)) dv

theorem sample76 (S : Edges n n) (X Y : RMat n n) :
    agrees S Y X ↔ samplingOp S Y = samplingOp S X := by
  constructor
  · intro h
    funext z
    exact h _ _ z.2
  · intro h i j hij
    exact congrFun h ⟨(i,j),hij⟩

theorem solution : Audit.A10219.claim_76 ↔ Audit.A10219s76.claim_1 := by
  constructor
  · intro h n _ M hm S hs
    obtain ⟨Y,hy,ho,hne⟩ := h n M S (right76 M hm) hs
    exact ⟨Y,left76 Y hy,hne,(sample76 S M Y).mp ho⟩
  · intro h n M S hm hs
    have hn : 0 < n := by
      by_contra! h0
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
      subst n
      apply hs
      ext x
      exact Fin.elim0 x.1
    obtain ⟨Y,hy,hne,ho⟩ := h n hn M (left76 M hm) S hs
    exact ⟨Y,right76 Y hy,(sample76 S M Y).mpr ho,hne⟩

end Sub.S11255
