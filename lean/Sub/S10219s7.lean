import Mathlib
import Audit.A10219
import Audit.A10219s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s7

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

open Audit.A10219s7

private theorem roots_eq (X : RMat m n) :
    singularValues X = (Finset.univ : Finset (Fin n)).val.map (fun i =>
      Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i)) := by
  unfold singularValues
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (isHermitian_conjTranspose_mul_self X).roots_charpoly_eq_eigenvalues,
      Multiset.map_map]
  rfl

private theorem nuclear_eq (X : RMat m n) (hn : 0 < n) : nuclearNorm X = nuc X := by
  rw [nuclearNorm, roots_eq, nuc_eigs X hn]
  rfl

private theorem op_square (X : RMat m n) :
    ‖X‖ ^ 2 = ‖(isHermitian_conjTranspose_mul_self X).eigenvalues‖ := by
  let h := isHermitian_conjTranspose_mul_self X
  let u := h.eigenvectorUnitary
  have g := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at g
  have v : (↑(star u) : RMat n n) * (Xᴴ * X) * (↑u : RMat n n) = diagonal h.eigenvalues := g
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_diagonal, ← v,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private theorem spec_eq (X : RMat m n) (hn : 0 < n) :
    Audit.A10219s7.spectralNorm X = ‖X‖ := by
  let a := (isHermitian_conjTranspose_mul_self X).eigenvalues
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hp : ∀ i, 0 ≤ a i := (posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg
  obtain ⟨k,hk⟩ := Finite.exists_max a
  have he : Real.sqrt (a k) = ‖X‖ := by
    have h : a k = ‖a‖ := by
      apply le_antisymm
      · exact (le_abs_self _).trans (norm_le_pi_norm a k)
      · apply (pi_norm_le_iff_of_nonneg (hp k)).mpr
        intro j
        rw [Real.norm_eq_abs, abs_of_nonneg (hp j)]
        exact hk j
    rw [h, show ‖a‖ = ‖X‖ ^ 2 from (op_square X).symm, Real.sqrt_sq (norm_nonneg _)]
  unfold Audit.A10219s7.spectralNorm
  rw [roots_eq]
  apply IsGreatest.csSup_eq
  constructor
  · simp only [Set.mem_ofPred_eq, Multiset.mem_map]
    exact ⟨k, Finset.mem_univ k, he⟩
  · intro t ht
    simp only [Set.mem_ofPred_eq, Multiset.mem_map] at ht
    obtain ⟨i,_,rfl⟩ := ht
    exact (Real.sqrt_le_sqrt (hk i)).trans he.le

private theorem duality (m n : ℕ) (hn : 0 < n) :
    ((∀ W H : RMat m n, pairing W H ≤ ‖W‖ * nuc H) ∧
      (∀ H : RMat m n, ∃ W : RMat m n, ‖W‖ = 1 ∧ pairing W H = ‖W‖ * nuc H)) ↔
    ((∀ W H : RMat m n, matInner W H ≤ Audit.A10219s7.spectralNorm W * nuclearNorm H) ∧
      (∀ H : RMat m n, ∃ W : RMat m n, Audit.A10219s7.spectralNorm W = 1 ∧
        matInner W H = Audit.A10219s7.spectralNorm W * nuclearNorm H)) := by
  simp only [fun (W : RMat m n) => spec_eq W hn, fun (H : RMat m n) => nuclear_eq H hn,
    matInner, pairing]

theorem solution : Audit.A10219.claim_7 ↔ Audit.A10219s7.claim_1 := by
  constructor
  · intro h m n
    exact (duality _ _ (Nat.succ_pos n)).mp (h _ _ (Nat.succ_pos m) (Nat.succ_pos n))
  · intro h m n hm hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (duality _ _ hn).mpr (h k l)

end Sub.S10219s7
