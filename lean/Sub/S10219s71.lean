import Mathlib
import Audit.A10219
import Audit.A10219s71

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s71

open Audit.A10219 Audit.A10219s71 Matrix
open scoped Matrix.Norms.L2Operator

variable {m n : ℕ}

private theorem op_square (X : RMat m n) :
    ‖X‖ ^ 2 = ‖(isHermitian_conjTranspose_mul_self X).eigenvalues‖ := by
  let h := isHermitian_conjTranspose_mul_self X
  let u := h.eigenvectorUnitary
  have g := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at g
  have v : (↑(star u) : RMat n n) * (Xᴴ * X) * (↑u : RMat n n) = diagonal h.eigenvalues := g
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_diagonal, ← v,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private theorem value_eq (X : RMat n n) (i : Fin n) :
    singularValue n X i = Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i) := by
  unfold singularValue
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, dite_eq_left (isHermitian_conjTranspose_mul_self X)]

private theorem value_pos (X : RMat n n) (i : Fin n) : 0 ≤ singularValue n X i := by
  rw [value_eq]
  exact Real.sqrt_nonneg _

private theorem spec_eq (X : RMat n n) (hn : 0 < n) :
    Audit.A10219s71.spectralNorm n X = ‖X‖ := by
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
  unfold Audit.A10219s71.spectralNorm
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨k, (value_eq X k).trans he⟩
  · rintro _ ⟨i,rfl⟩
    rw [value_eq]
    exact (Real.sqrt_le_sqrt (hk i)).trans he.le

private theorem diag_spec (X : RMat n n) (hn : 0 < n) :
    ‖diagonal (singularValue n X)‖ = Audit.A10219s71.spectralNorm n X := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [l2_opNorm_diagonal]
  obtain ⟨k,hk⟩ := Finite.exists_max (singularValue n X)
  have h : ‖singularValue n X‖ = singularValue n X k := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (value_pos X k)).mpr
      intro j
      rw [Real.norm_eq_abs, abs_of_nonneg (value_pos X j)]
      exact hk j
    · exact (le_abs_self _).trans (norm_le_pi_norm _ _)
  rw [h]
  symm
  exact IsGreatest.csSup_eq ⟨Set.mem_range_self k, by rintro _ ⟨j,rfl⟩; exact hk j⟩

private theorem gram_roots (X U V : RMat n n) (s : Fin n → ℝ) (h : thinSVD X U V s) :
    ((Xᴴ * X).charpoly.roots.map Real.sqrt) = Finset.univ.val.map s := by
  obtain ⟨hu,hv,hs,hx⟩ := h
  unfold frame at hu hv
  have hg : Xᴴ * X = V * (diagonal s * (diagonal s * Vᵀ)) := by
    rw [hx, singularExpansion, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose, transpose_mul, diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hu, Matrix.one_mul]
  let d : Fin n → ℝ := fun i => s i * s i
  have hp : (Xᴴ * X).charpoly = (diagonal d).charpoly := by
    rw [hg, charpoly_mul_comm]
    simp only [Matrix.mul_assoc, hv, Matrix.mul_one, diagonal_mul_diagonal]
    rfl
  have hr : (diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [charpoly_diagonal]
    have r := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)
    rw [Multiset.map_map] at r
    exact r
  rw [hp, hr, Multiset.map_map]
  apply congrArg (fun f => Finset.univ.val.map f)
  funext i
  exact Real.sqrt_mul_self (hs i)

private theorem list_eq (X U V : RMat n n) (s : Fin n → ℝ) (h : thinSVD X U V s) (q : ℝ) :
    schattenNorm n q X = schattenList s q := by
  have he : Finset.univ.val.map (singularValue n X) = Finset.univ.val.map s := by
    rw [← gram_roots X U V s h,
      (isHermitian_conjTranspose_mul_self X).roots_charpoly_eq_eigenvalues, Multiset.map_map]
    exact congrArg (fun f => Finset.univ.val.map f) (funext (value_eq X))
  have he' := congrArg (fun t : Multiset ℝ => (t.map (fun x => x ^ q)).sum) he
  simp only [Multiset.map_map] at he'
  unfold schattenList schattenNorm
  rw [one_div]
  exact congrArg (fun x : ℝ => x ^ q⁻¹) he'

theorem solution : Audit.A10219.claim_71 ↔ Audit.A10219s71.claim_1 := by
  constructor
  · intro h n q X hn hq hl
    have ht : thinSVD (diagonal (singularValue n X)) 1 1 (singularValue n X) := by
      refine ⟨by simp [frame], by simp [frame], value_pos X, ?_⟩
      simp [singularExpansion]
    have t := h n _ 1 1 _ q hn ht hq hl
    rw [diag_spec X hn] at t
    unfold schattenNorm
    rw [one_div]
    exact t
  · intro h n X U V s q hn hs hq hl
    have t := h n q X hn hq hl
    rw [spec_eq X hn, list_eq X U V s hs q] at t
    exact t

end Sub.S10219s71
