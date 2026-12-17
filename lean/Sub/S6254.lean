import Mathlib
import Audit.A4033
import Audit.A4033s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6254

lemma moveS_eq_shiftSet {i j : ℕ} (hij : j ≠ i) (A : Finset ℕ) :
    Audit.A4033.moveS i j A = Audit.A4033s10.shiftSet i j A := by
  unfold Audit.A4033.moveS Audit.A4033s10.shiftSet UV.compress
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · simp [hi, hj]
    · have h1 : Disjoint ({j} : Finset ℕ) A ∧ ({i} : Finset ℕ) ⊆ A := by
        simp [hi, hj]
      rw [ite_eq_left h1, ite_eq_left ⟨hi, hj⟩]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
        Finset.mem_erase]
      by_cases hxj : x = j
      · subst hxj; simp [hij]
      · simp [hxj, and_comm]
  · simp [hi]

lemma moveF_eq_shiftFam {i j : ℕ} (hij : j ≠ i) (F : Finset (Finset ℕ)) :
    Audit.A4033.moveF i j F = Audit.A4033s10.shiftFam i j F := by
  unfold Audit.A4033.moveF Audit.A4033s10.shiftFam
  have hcm : ∀ A : Finset ℕ, UV.compress ({j} : Finset ℕ) {i} A = Audit.A4033s10.shiftSet i j A :=
    fun A => moveS_eq_shiftSet hij A
  ext B
  rw [UV.mem_compression, Finset.mem_image]
  constructor
  · rintro (⟨hBF, hcomp⟩ | ⟨hBnF, A, hAF, hAeq⟩)
    · refine ⟨B, hBF, ?_⟩
      rw [← hcm B]
      simp [hcomp]
    · refine ⟨A, hAF, ?_⟩
      rw [← hcm A, hAeq]
      simp [hBnF]
  · rintro ⟨A, hAF, hB⟩
    rw [← hcm A] at hB
    by_cases hmem : UV.compress ({j} : Finset ℕ) {i} A ∈ F
    · rw [ite_eq_right (not_not.mpr hmem)] at hB
      subst hB
      exact Or.inl ⟨hAF, hmem⟩
    · rw [ite_eq_left hmem] at hB
      subst hB
      exact Or.inr ⟨hmem, A, hAF, rfl⟩

lemma meetsFam_iff_isIntersecting (F : Finset (Finset ℕ)) :
    Audit.A4033.meetsFam F ↔ Audit.A4033s10.isIntersecting F := by
  unfold Audit.A4033.meetsFam Audit.A4033s10.isIntersecting
  constructor
  · intro h A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.mp (h hA hB)
  · intro h A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (h A hA B hB)

lemma shiftedF_iff_isShifted (n : ℕ) (F : Finset (Finset ℕ)) :
    Audit.A4033.shiftedF n F ↔ Audit.A4033s10.isShifted n F := by
  unfold Audit.A4033.shiftedF Audit.A4033.shiftedFrom Audit.A4033s10.isShifted
  constructor
  · intro h j i hj hji hi
    rw [← moveF_eq_shiftFam (Nat.ne_of_lt hji)]
    exact h hj hji hi
  · intro h i j hj hji hi
    rw [moveF_eq_shiftFam (Nat.ne_of_lt hji)]
    exact h j i hj hji hi

lemma lastHalf_eq_kappa (A : Finset ℕ) :
    Audit.A4033.lastHalf A = Audit.A4033s10.kappa A := by
  set m := Audit.A4033.lastHalf A
  set k := Audit.A4033s10.kappa A
  have hk_mem : k ∈ (Finset.range (A.card + 1)).filter
      (fun t => (A ∩ Finset.Icc 1 (2 * t)).card = t) :=
    Finset.max'_mem _ _
  have hk_lt : k < A.card + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_eq : (A ∩ Finset.Icc 1 (2 * k)).card = k := (Finset.mem_filter.mp hk_mem).2
  have hk_le_m : k ≤ m := by
    apply Finset.le_max'
    rw [Audit.A4033.thresholds, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk_lt, le_of_eq hk_eq.symm⟩
  have hm_mem : m ∈ Audit.A4033.thresholds A := Finset.max'_mem _ _
  rw [Audit.A4033.thresholds, Finset.mem_filter, Finset.mem_range] at hm_mem
  have hm_lt : m < A.card + 1 := hm_mem.1
  have hm_le : m ≤ (A ∩ Finset.Icc 1 (2 * m)).card := hm_mem.2
  have hm_eq : (A ∩ Finset.Icc 1 (2 * m)).card = m := by
    by_contra hne
    have hgt : m + 1 ≤ (A ∩ Finset.Icc 1 (2 * m)).card := by omega
    have hsub : Finset.Icc 1 (2 * m) ⊆ Finset.Icc 1 (2 * (m + 1)) :=
      Finset.Icc_subset_Icc_right (by omega)
    have hmono : (A ∩ Finset.Icc 1 (2 * m)).card ≤ (A ∩ Finset.Icc 1 (2 * (m + 1))).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hsub)
    have hbd : (A ∩ Finset.Icc 1 (2 * (m + 1))).card ≤ A.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hm1_mem : m + 1 ∈ Audit.A4033.thresholds A := by
      rw [Audit.A4033.thresholds, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, le_trans hgt hmono⟩
    have hm1_le : m + 1 ≤ m := Finset.le_max' _ _ hm1_mem
    omega
  have hm_le_k : m ≤ k := by
    apply Finset.le_max'
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hm_lt, hm_eq⟩
  exact le_antisymm hm_le_k hk_le_m

lemma starMap_eq_phi (A : Finset ℕ) :
    Audit.A4033.starMap A = Audit.A4033s10.phi A := by
  unfold Audit.A4033.starMap Audit.A4033.flipHalf Audit.A4033.initialN Audit.A4033s10.phi
  rw [lastHalf_eq_kappa]

theorem solution : Audit.A4033.claim_10 ↔ Audit.A4033s10.claim_1 := by
  constructor
  · intro h n r hr hn F hU hS hM hImg
    apply h n r hr hn F hU
    · exact (shiftedF_iff_isShifted n F).mpr hS
    · exact (meetsFam_iff_isIntersecting F).mpr hM
    · have hfn : Audit.A4033.starMap = Audit.A4033s10.phi := funext starMap_eq_phi
      rw [hfn]
      exact hImg
  · intro h n r hr hn F hU hS hM hImg
    apply h n r hr hn F hU
    · exact (shiftedF_iff_isShifted n F).mp hS
    · exact (meetsFam_iff_isIntersecting F).mp hM
    · have hfn : Audit.A4033.starMap = Audit.A4033s10.phi := funext starMap_eq_phi
      rw [← hfn]
      exact hImg

end Sub.S6254
