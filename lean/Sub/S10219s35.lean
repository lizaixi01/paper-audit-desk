import Mathlib
import Audit.A10219
import Audit.A10219s35

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s35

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

open Audit.A10219s35

private noncomputable def padded (X : RMat m n) : RMat (m+n) (m+n) :=
  (fromBlocks (0 : RMat m m) X (0 : RMat n m) (0 : RMat n n)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm

private theorem pad_mix (X Y : RMat m n) (s t : ℝ) :
    s • padded X + t • padded Y = padded (s • X + t • Y) := by
  let V := Fin m ⊕ Fin n
  let F (A : RMat m n) := fromBlocks (0 : RMat m m) A (0 : RMat n m) (0 : RMat n n)
  have eq : s • F X + t • F Y = F (s • X + t • Y) := by
    unfold F
    rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add]
    simp
  exact congrArg (fun Z : Matrix V V ℝ =>
    Z.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) eq

private theorem pad_poly (X : RMat m n) :
    ((padded X)ᴴ * padded X).charpoly =
      (0 : RMat m m).charpoly * (Xᴴ * X).charpoly := by
  unfold padded
  rw [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  exact (charpoly_reindex finSumFinEquiv
    (fromBlocks (0 : RMat m m) (0 : RMat m n) (0 : RMat n m) (Xᴴ * X))).trans
        (charpoly_fromBlocks_zero₁₂ _ _ _)

private theorem roots_sum (X : RMat m n) :
    ((Xᴴ * X).charpoly.roots.map Real.sqrt).sum =
      ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i) := by
  rw [(isHermitian_conjTranspose_mul_self X).roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

private theorem sum_as_nuc (X : RMat m n) :
    ((Xᴴ * X).charpoly.roots.map Real.sqrt).sum = nuc X := by
  rw [roots_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.sum_of_isEmpty, nuc]
    symm
    apply IsGreatest.csSup_eq
    constructor
    · exact ⟨0, by simp, by simp [pairing]⟩
    · rintro _ ⟨W, _, rfl⟩
      simp [pairing]
  · exact (nuc_eigs X hn).symm

private theorem pad_norm (X : RMat m n) :
    nuclearNorm (m+n) (padded X) = nuc X := by
  unfold nuclearNorm
  rw [← roots_sum, pad_poly, Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero
    (charpoly_monic _).ne_zero), charpoly_zero, Polynomial.roots_X_pow, Multiset.map_add,
    Multiset.sum_add, sum_as_nuc]
  have hz (k : ℕ) : ((k • ({0} : Multiset ℝ)).map Real.sqrt).sum = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih]; simp
  rw [hz, zero_add]

private theorem sq_norm (X : RMat n n) : nuclearNorm n X = nuc X :=
  (roots_sum X).symm.trans (sum_as_nuc X)

theorem solution : Audit.A10219.claim_35 ↔ Audit.A10219s35.claim_1 := by
  constructor
  · intro h n X Y t hl hu
    rw [sq_norm, sq_norm, sq_norm, add_comm ((1 - t) • X), add_comm ((1 - t) * nuc X)]
    exact h n n Y X t hl hu
  · intro h m n X Y t hl hu
    have ht := h (m + n) (padded Y) (padded X) t hl hu
    rw [pad_mix, pad_norm, pad_norm, pad_norm, add_comm ((1 - t) • Y),
        add_comm ((1 - t) * nuc Y)] at ht
    exact ht

end Sub.S10219s35
