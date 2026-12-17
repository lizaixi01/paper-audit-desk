import Mathlib
import Audit.A4033
import Audit.A4033s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6261

lemma moveS_eq_shiftSet {i j : ℕ} (hij : j ≠ i) (A : Finset ℕ) :
    Audit.A4033.moveS i j A = Audit.A4033s28.shiftSet i j A := by
  unfold Audit.A4033.moveS Audit.A4033s28.shiftSet UV.compress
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
    Audit.A4033.moveF i j F = Audit.A4033s28.shiftFam i j F := by
  unfold Audit.A4033.moveF Audit.A4033s28.shiftFam
  have hcm : ∀ A : Finset ℕ, UV.compress ({j} : Finset ℕ) {i} A = Audit.A4033s28.shiftSet i j A :=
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
    Audit.A4033.meetsFam F ↔ Audit.A4033s28.isIntersecting F := by
  unfold Audit.A4033.meetsFam Audit.A4033s28.isIntersecting
  constructor
  · intro h A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.mp (h hA hB)
  · intro h A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (h A hA B hB)

lemma not_hasCenter_iff_isNonStar {n r : ℕ} (hn : 1 ≤ n) {F : Finset (Finset ℕ)}
    (hF : F ⊆ Audit.A4033s28.uniformFam n r) :
    ¬ Audit.A4033.hasCenter n F ↔ Audit.A4033s28.isNonStar F := by
  unfold Audit.A4033.hasCenter Audit.A4033.initialN Audit.A4033s28.isNonStar
  constructor
  · intro hnc
    have hne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hnc
      refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
      intro A hA
      rw [hempty] at hA
      exact absurd hA (Finset.notMem_empty A)
    refine ⟨hne, fun z => ?_⟩
    by_cases hz : z ∈ Finset.Icc 1 n
    · by_contra hall
      push Not at hall
      exact hnc ⟨z, hz, hall⟩
    · obtain ⟨A, hA⟩ := hne
      have hAsub : A ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp (hF hA)).1
      exact ⟨A, hA, fun hzA => hz (hAsub hzA)⟩
  · rintro ⟨_, hns⟩ ⟨x, _, hx⟩
    obtain ⟨A, hA, hxA⟩ := hns x
    exact hxA (hx A hA)

lemma moveStep_iff_shiftGe2Step (n : ℕ) (F G : Finset (Finset ℕ)) :
    Audit.A4033.moveStep 2 n F G ↔ Audit.A4033s28.shiftGe2Step n F G := by
  unfold Audit.A4033.moveStep Audit.A4033s28.shiftGe2Step
  constructor
  · rintro ⟨i, j, hj, hji, hi, rfl⟩
    exact ⟨j, i, hj, hji, hi, moveF_eq_shiftFam (Nat.ne_of_lt hji) F⟩
  · rintro ⟨j, i, hj, hji, hi, rfl⟩
    exact ⟨i, j, hj, hji, hi, moveF_eq_shiftFam (Nat.ne_of_lt hji) F⟩

lemma movePath_iff_reflTransGen (n : ℕ) (F G : Finset (Finset ℕ)) :
    Audit.A4033.movePath 2 n F G ↔ Relation.ReflTransGen (Audit.A4033s28.shiftGe2Step n) F G := by
  have hrel : Audit.A4033.moveStep 2 n = Audit.A4033s28.shiftGe2Step n := by
    funext X Y
    exact propext (moveStep_iff_shiftGe2Step n X Y)
  rw [Audit.A4033.movePath, hrel]

lemma shiftedFrom_iff_isShiftedGe2 (n : ℕ) (G : Finset (Finset ℕ)) :
    Audit.A4033.shiftedFrom 2 n G ↔ Audit.A4033s28.isShiftedGe2 n G := by
  unfold Audit.A4033.shiftedFrom Audit.A4033s28.isShiftedGe2
  constructor
  · intro h j i hj hji hi
    rw [← moveF_eq_shiftFam (Nat.ne_of_lt hji)]
    exact h hj hji hi
  · intro h i j hj hji hi
    rw [moveF_eq_shiftFam (Nat.ne_of_lt hji)]
    exact h j i hj hji hi

lemma initialN_erase_two_eq {r : ℕ} (hr : 2 ≤ r) :
    (Audit.A4033.initialN (r + 1)).erase 2 = insert 1 (Finset.Icc 3 (r + 1)) := by
  ext x
  simp only [Audit.A4033.initialN, Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
  omega

lemma coreFam_subset_union_pairFam {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r < n)
    {G : Finset (Finset ℕ)}
    (hC : Audit.A4033.specialC r ∈ G)
    (hE : (Audit.A4033.initialN (r + 1)).erase 2 ∈ G) :
    Audit.A4033.coreFam r ⊆ G ∪ Audit.A4033.pairFam n r := by
  intro A hA
  rw [Audit.A4033.coreFam, Audit.A4033.layer, Finset.mem_powersetCard] at hA
  obtain ⟨hAsub, hAcard⟩ := hA
  rw [Finset.mem_union]
  by_cases h1 : 1 ∈ A
  · by_cases h2 : 2 ∈ A
    · right
      rw [Audit.A4033.pairFam, Finset.mem_filter, Audit.A4033.layer, Finset.mem_powersetCard]
      refine ⟨⟨hAsub.trans ?_, hAcard⟩, h1, h2⟩
      exact Finset.Icc_subset_Icc_right (by omega)
    · left
      have hsub2 : A ⊆ (Audit.A4033.initialN (r + 1)).erase 2 :=
        Finset.subset_erase.mpr ⟨hAsub, h2⟩
      have hmem2 : 2 ∈ Audit.A4033.initialN (r + 1) := by
        rw [Audit.A4033.initialN, Finset.mem_Icc]; omega
      have hcard2 : ((Audit.A4033.initialN (r + 1)).erase 2).card = r := by
        rw [Finset.card_erase_of_mem hmem2, Audit.A4033.initialN, Nat.card_Icc]
        omega
      have heq : A = (Audit.A4033.initialN (r + 1)).erase 2 :=
        Finset.eq_of_subset_of_card_le hsub2 (by omega)
      rwa [heq]
  · left
    have hsub1 : A ⊆ Audit.A4033.specialC r := by
      intro x hx
      have hxr := hAsub hx
      rw [Audit.A4033.initialN, Finset.mem_Icc] at hxr
      rw [Audit.A4033.specialC, Finset.mem_Icc]
      have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
      omega
    have hcard1 : (Audit.A4033.specialC r).card = r := by
      rw [Audit.A4033.specialC, Nat.card_Icc]
      omega
    have heq : A = Audit.A4033.specialC r :=
      Finset.eq_of_subset_of_card_le hsub1 (by omega)
    rwa [heq]

theorem solution : Audit.A4033.claim_28 ↔ Audit.A4033s28.claim_1 := by
  constructor
  · intro h n r hr hn F G hU hM hNS h1 hPath hSh
    have h1' : ∀ A ∈ Audit.A4033.moveF 2 1 F, 1 ∈ A := by
      rw [moveF_eq_shiftFam (by decide : (1 : ℕ) ≠ 2)]
      exact h1
    have hres := h n r hr hn F hU
      ((meetsFam_iff_isIntersecting F).mpr hM)
      ((not_hasCenter_iff_isNonStar (by omega) hU).mpr hNS)
      h1'
      G
      ((movePath_iff_reflTransGen n F G).mpr hPath)
      ((shiftedFrom_iff_isShiftedGe2 n G).mpr hSh)
    rw [initialN_erase_two_eq hr] at hres
    exact ⟨hres.1, hres.2.1⟩
  · intro h n r hr hn F hU hM hNC h1 G hPath hSh
    have h1' : ∀ A ∈ Audit.A4033s28.shiftFam 2 1 F, 1 ∈ A := by
      rw [← moveF_eq_shiftFam (by decide : (1 : ℕ) ≠ 2)]
      exact h1
    have hres := h n r hr hn F G hU
      ((meetsFam_iff_isIntersecting F).mp hM)
      ((not_hasCenter_iff_isNonStar (by omega) hU).mp hNC)
      h1'
      ((movePath_iff_reflTransGen n F G).mp hPath)
      ((shiftedFrom_iff_isShiftedGe2 n G).mp hSh)
    have hE : (Audit.A4033.initialN (r + 1)).erase 2 ∈ G := by
      rw [initialN_erase_two_eq hr]
      exact hres.2
    exact ⟨hres.1, hE, coreFam_subset_union_pairFam hr hn hres.1 hE⟩

end Sub.S6261
