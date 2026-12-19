import Mathlib
import Audit.A7272

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8250

open Audit.A7272

open Matrix Finset
open scoped Classical

private lemma scale_large {d : ℕ} (hd : 3 ≤ d) : 1 < scale d := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  unfold scale
  nlinarith [Real.sq_sqrt (show 0 ≤ (d:ℝ)-1 by linarith),
    Real.sqrt_nonneg ((d:ℝ)-1)]

private lemma row_bound {n d : ℕ} (hd : 3 ≤ d) {G : Net n} (hg : bounded G d)
    (x : Fin n → ℂ) (i : Fin n) {M : ℝ} (hm : 0 ≤ M)
    (hx : ∀ j, G.Adj i j → ‖x j‖ ≤ M) :
    ‖(normalized G d).mulVec x i‖ ≤ d * ((scale d)⁻¹*M) := by
  let U := univ.filter (fun j => G.Adj i j)
  have hcard : U.card ≤ d := by
    have h := (hg i).2
    rw [deg,Set.ncard_eq_toFinset_card] at h
    have he : U = (Set.toFinite (G.neighborSet i)).toFinset := by
      ext j
      simp [U]
    rwa [he]
  have hs := (one_pos.trans (scale_large hd)).le
  have he : (normalized G d).mulVec x i = ∑ j ∈ U, (scale d : ℂ)⁻¹*x j := by
    unfold U
    rw [mulVec_apply,dotProduct,sum_filter]
    exact sum_congr rfl fun j _ => by simp [row,normalized,ite_mul]
  rw [he]
  calc
    _ ≤ ∑ j ∈ U, ‖(scale d : ℂ)⁻¹*x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ U, (scale d)⁻¹*M := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hx j (mem_filter.mp hj).2) (inv_nonneg.mpr hs)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (mul_nonneg (inv_nonneg.mpr hs) hm)

private lemma row_ineq {n d : ℕ} (hd : 3 ≤ d) {G : Net n} (hg : bounded G d)
    {z : ℂ} {x b : Fin n → ℂ}
    (he : (normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec x = b)
    (i : Fin n) {M : ℝ} (hm : 0 ≤ M) (hx : ∀ j, G.Adj i j → ‖x j‖ ≤ M) :
    ‖z‖*‖x i‖ ≤ d*((scale d)⁻¹*M)+‖b i‖ := by
  rw [sub_mulVec,smul_mulVec,one_mulVec] at he
  have hi : z*x i = (normalized G d).mulVec x i - b i :=
    by rw [←he,Pi.sub_apply,sub_sub_cancel]; rfl
  rw [←norm_mul,hi]
  exact (norm_sub_le _ _).trans (add_le_add_left (row_bound hd hg x i hm hx) _)

private lemma coarse_row {n d : ℕ} (hd : 3 ≤ d) {G : Net n} (hg : bounded G d)
    {z : ℂ} {x b : Fin n → ℂ}
    (he : (normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec x = b)
    (i : Fin n) {M : ℝ} (hm : 0 ≤ M) (hx : ∀ j, G.Adj i j → ‖x j‖ ≤ M) :
    ‖z‖*‖x i‖ ≤ (d:ℝ)*M+‖b i‖ := by
  apply le_trans (row_ineq hd hg he i hm hx)
  gcongr
  exact mul_le_of_le_one_left hm (inv_lt_one_of_one_lt₀ (scale_large hd)).le

private lemma resolvent_unit {n d : ℕ} (hd : 3 ≤ d) {G : Net n} (hg : bounded G d)
    {z : ℂ} (hz : 2*(d:ℝ)-1 ≤ ‖z‖) :
    IsUnit (normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  apply sub_eq_zero.mp
  let A := normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)
  have h0 : A.mulVec (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
  funext i
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => ‖(x-y) j‖) ⟨i,mem_univ _⟩
  have h := coarse_row hd hg h0 k (norm_nonneg _) (fun j _ => hk j (mem_univ _))
  rw [Pi.zero_apply,norm_zero,add_zero] at h
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hm : ‖(x-y) k‖ ≤ 0 := by nlinarith [norm_nonneg ((x-y) k)]
  exact norm_le_zero_iff.mp ((hk i (mem_univ _)).trans hm)

-- Taking two steps at the diagonal uses the absence of loops and also
-- covers d=3 without needing the crude row-sum bound to be at most d-1.
private lemma column_max {n d : ℕ} (hd : 3 ≤ d) {G : Net n} (hg : bounded G d)
    {z : ℂ} (hz : 2*(d:ℝ)-1 ≤ ‖z‖) {x : Fin n → ℂ} {j : Fin n}
    (he : (normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec x =
      fun i => if i=j then 1 else 0)
    (i : Fin n) : ‖x i‖ ≤ 1 / (d:ℝ) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d:ℝ) := by linarith
  have hz' : 5*(d:ℝ) ≤ 3*‖z‖ := by linarith
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => ‖x i‖) ⟨j,mem_univ _⟩
  have away (u : Fin n) (hu : u ≠ j) : ‖x u‖ ≤ (3/5)*‖x k‖ := by
    have ht := coarse_row hd hg he u (norm_nonneg _) (fun v _ => hk v (mem_univ _))
    simp only [ite_eq_right hu,norm_zero,add_zero] at ht
    apply le_of_mul_le_mul_left _ hpos
    linarith [mul_le_mul_of_nonneg_right hz' (norm_nonneg (x u))]
  apply le_trans (hk i (mem_univ _))
  apply (le_div_iff₀ hpos).mpr
  by_cases hkj : k = j
  · subst k
    have h := coarse_row hd hg he j (show 0 ≤ (3/5)*‖x j‖ by positivity)
      (fun v hv => away v hv.ne.symm)
    simp only [ite_true,norm_one] at h
    linarith [mul_le_mul_of_nonneg_right hz' (norm_nonneg (x j)),
      mul_nonneg hpos.le (norm_nonneg (x j))]
  have hk0 : ‖x k‖ = 0 := by linarith [away k hkj,norm_nonneg (x k)]
  simp [hk0]

private lemma by_distance {n d : ℕ} (hd : 3 ≤ d) {G : Net n} (hg : bounded G d)
    {z : ℂ} (hz : 2*(d:ℝ)-1 ≤ ‖z‖) {x : Fin n → ℂ} {j : Fin n}
    (he : (normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec x =
      fun i => if i=j then 1 else 0)
    (r : ℕ) (i : Fin n) (hr : G.Reachable i j → r ≤ G.dist i j) :
    ‖x i‖ ≤ (scale d)⁻¹ ^ r := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < scale d := one_pos.trans (scale_large hd)
  induction r generalizing i with
  | zero =>
    rw [pow_zero]
    exact (column_max hd hg hz he i).trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ)<1) (by linarith) |>.trans (by norm_num))
  | succ r ih =>
    have hne : i ≠ j := by
      rintro rfl
      have := hr (.refl _)
      simp at this
    have hx (v : Fin n) (h : G.Adj i v) : ‖x v‖ ≤ (scale d)⁻¹ ^ r := by
      apply ih
      intro hv
      have hh := hr (h.reachable.trans hv)
      have hl := h.reachable.dist_triangle_left j
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at hl
      omega
    have h := row_ineq hd hg he i (by positivity) hx
    simp only [ite_eq_right hne,norm_zero,add_zero] at h
    rw [pow_succ']
    apply le_of_mul_le_mul_left _ (by linarith : 0 < ‖z‖)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem prove_claim_14 : Audit.A7272.claim_14 := by
  intro d n hd G hg z hz
  let A := normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hu : IsUnit A := resolvent_unit hd hg hz
  refine ⟨hu,?_⟩
  intro i j
  let x := fun v => A⁻¹ v j
  have he : A.mulVec x = fun v => if v = j then 1 else 0 := by
    funext v
    change (A * A⁻¹) v j = _
    rw [mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.one_apply]
  refine ⟨column_max hd hg hz he i,?_⟩
  unfold decay
  split
  · exact by_distance hd hg hz he _ i fun _ => le_rfl
  next hn =>
    have hs : 1 < scale d := scale_large hd
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (one_pos.trans hs).le) (inv_lt_one_of_one_lt₀ hs)
    exact ge_of_tendsto' ht fun r => by_distance hd hg hz he r i fun h => (hn h).elim

end Sub.S8250
