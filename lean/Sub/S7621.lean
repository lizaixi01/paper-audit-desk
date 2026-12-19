import Mathlib
import Audit.A6764

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7621

open Matrix
open Audit.A6764


variable {N : ℕ}

noncomputable def supp (x : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i => x i ≠ 0

lemma mem_supp {x : Fin N → ℝ} {i : Fin N} : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

lemma supp_nonneg {x : Fin N → ℝ} (hx : 0 ≤ x) {i : Fin N} : i ∈ supp x ↔ 0 < x i := by
  rw [mem_supp]
  exact ⟨fun h => lt_of_le_of_ne (hx i) (Ne.symm h), fun h => ne_of_gt h⟩

lemma supp_eq_empty {x : Fin N → ℝ} : supp x = ∅ ↔ x = 0 := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hmem : i ∈ supp x := (mem_supp).2 hi
    rw [h] at hmem
    simp at hmem
  · intro h
    ext i
    simp [supp, h]

noncomputable def pp (x : Fin N → ℝ) : Fin N → ℝ := fun i => max (x i) 0
noncomputable def nn (x : Fin N → ℝ) : Fin N → ℝ := fun i => max (-x i) 0

lemma pp_apply (x : Fin N → ℝ) (i : Fin N) : pp x i = max (x i) 0 := rfl
lemma nn_apply (x : Fin N → ℝ) (i : Fin N) : nn x i = max (-x i) 0 := rfl

lemma pp_nonneg (x : Fin N → ℝ) : 0 ≤ pp x := fun i => le_max_right _ _
lemma nn_nonneg (x : Fin N → ℝ) : 0 ≤ nn x := fun i => le_max_right _ _

lemma pp_mul_nn (x : Fin N → ℝ) (i : Fin N) : pp x i * nn x i = 0 := by
  rw [pp_apply, nn_apply]
  by_cases h : 0 ≤ x i
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

lemma sub_pp_nn (x : Fin N → ℝ) : pp x - nn x = x := by
  funext i
  rw [Pi.sub_apply, pp_apply, nn_apply]
  by_cases h : 0 ≤ x i
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

lemma nn_eq_pp_neg (x : Fin N → ℝ) : nn x = pp (-x) := rfl

lemma transpose_of_posSemidef {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) :
    G.transpose = G := by
  have h := hG.isHermitian.eq
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma posSemidef_dotProduct_eq_zero_iff {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef)
    {x : Fin N → ℝ} : x ⬝ᵥ G *ᵥ x = 0 ↔ G *ᵥ x = 0 := by
  have h := hG.dotProduct_mulVec_zero_iff (x := x)
  simpa using h

lemma dotProduct_symm {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef)
    (u v : Fin N → ℝ) : u ⬝ᵥ G *ᵥ v = v ⬝ᵥ G *ᵥ u := by
  have hsym : Gᵀ = G := transpose_of_posSemidef hG
  have h := Matrix.dotProduct_transpose_mulVec G u v
  rwa [hsym] at h

lemma mulVec_pp {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef)
    (hoff : ∀ i j, i ≠ j → G i j ≤ 0) {x : Fin N → ℝ} (hx : G *ᵥ x = 0) :
    G *ᵥ pp x = 0 := by
  have hxq : x ⬝ᵥ G *ᵥ x = 0 := by rw [hx]; simp
  have hq : pp x ⬝ᵥ G *ᵥ pp x + nn x ⬝ᵥ G *ᵥ nn x - 2 * (pp x ⬝ᵥ G *ᵥ nn x) = 0 := by
    have hsub : x = pp x - nn x := (sub_pp_nn x).symm
    conv at hxq => rw [hsub]
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct] at hxq
    rw [dotProduct_symm hG (nn x) (pp x)] at hxq
    linarith
  have hq1 : 0 ≤ pp x ⬝ᵥ G *ᵥ pp x := hG.dotProduct_mulVec_nonneg _
  have hq2 : 0 ≤ nn x ⬝ᵥ G *ᵥ nn x := hG.dotProduct_mulVec_nonneg _
  have hc : pp x ⬝ᵥ G *ᵥ nn x ≤ 0 := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst hij
      have h0 : pp x i * (G i i * nn x i) = 0 := by
        calc pp x i * (G i i * nn x i) = (pp x i * nn x i) * G i i := by ring
          _ = 0 := by rw [pp_mul_nn]; ring
      exact le_of_eq h0
    · have h1 : (0 : ℝ) ≤ pp x i := pp_nonneg x i
      have h2 : 0 ≤ nn x j := nn_nonneg x j
      have h3 : G i j ≤ 0 := hoff i j hij
      calc pp x i * (G i j * nn x j) = (pp x i * nn x j) * G i j := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) h3
  have hq1eq : pp x ⬝ᵥ G *ᵥ pp x = 0 := by linarith
  simpa using (posSemidef_dotProduct_eq_zero_iff hG).mp hq1eq

noncomputable def mm (x y : Fin N → ℝ) : Fin N → ℝ := fun i => min (x i) (y i)

lemma mm_apply (x y : Fin N → ℝ) (i : Fin N) : mm x y i = min (x i) (y i) := rfl

lemma mm_eq_sub_pp (x y : Fin N → ℝ) : mm x y = x - pp (x - y) := by
  funext i
  rw [Pi.sub_apply, pp_apply, Pi.sub_apply, mm_apply]
  by_cases h : x i ≤ y i
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

lemma mm_nonneg {x y : Fin N → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mm x y :=
  fun i => le_min (hx i) (hy i)

lemma supp_mm {x y : Fin N → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    supp (mm x y) = supp x ∩ supp y := by
  ext i
  rw [mem_supp, Finset.mem_inter, mem_supp, mem_supp, mm_apply]
  constructor
  · intro h
    have hy' : (0 : ℝ) ≤ y i := hy i
    have hx' : (0 : ℝ) ≤ x i := hx i
    exact ⟨fun h0 => h (by rw [h0]; exact le_antisymm (min_le_left _ _) (le_min le_rfl hy')),
      fun h0 => h (by rw [h0]; exact le_antisymm (min_le_right _ _) (le_min hx' le_rfl))⟩
  · rintro ⟨h1, h2⟩
    exact ne_of_gt (lt_min (lt_of_le_of_ne (hx i) (Ne.symm h1)) (lt_of_le_of_ne (hy i) (Ne.symm h2)))


variable {K : Submodule ℝ (Fin N → ℝ)}

def IsMinSupp (S : Finset (Fin N)) : Prop :=
  ∃ x ∈ K, 0 ≤ x ∧ x ≠ 0 ∧ supp x = S ∧ ∀ z ∈ K, 0 ≤ z → z ≠ 0 → supp z ⊆ S → S ⊆ supp z

abbrev MinIdx (K : Submodule ℝ (Fin N → ℝ)) := { S : Finset (Fin N) // IsMinSupp (K := K) S }

noncomputable def Y (S : MinIdx K) : Fin N → ℝ := Classical.choose S.2

lemma Y_mem (S : MinIdx K) : Y S ∈ K := (Classical.choose_spec S.2).1
lemma Y_nonneg (S : MinIdx K) : 0 ≤ Y S := (Classical.choose_spec S.2).2.1
lemma Y_ne_zero (S : MinIdx K) : Y S ≠ 0 := (Classical.choose_spec S.2).2.2.1
lemma Y_supp (S : MinIdx K) : supp (Y S) = S.1 := (Classical.choose_spec S.2).2.2.2.1
lemma Y_min (S : MinIdx K) :
    ∀ z ∈ K, 0 ≤ z → z ≠ 0 → supp z ⊆ S.1 → S.1 ⊆ supp z :=
  (Classical.choose_spec S.2).2.2.2.2

lemma Y_nonempty (S : MinIdx K) : S.1.Nonempty := by
  rw [← Y_supp S, Finset.nonempty_iff_ne_empty]
  intro h
  exact Y_ne_zero S (supp_eq_empty.mp h)

lemma mm_mem (hK : ∀ x ∈ K, pp x ∈ K) {x y : Fin N → ℝ} (hx : x ∈ K) (hy : y ∈ K) : mm x y ∈ K := by
  rw [mm_eq_sub_pp]
  exact K.sub_mem hx (hK _ (K.sub_mem hx hy))

lemma disjoint_supp (hK : ∀ x ∈ K, pp x ∈ K) (S T : MinIdx K) (h : S ≠ T) : Disjoint S.1 T.1 := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hzK : mm (Y S) (Y T) ∈ K := mm_mem hK (Y_mem S) (Y_mem T)
  have hznn : 0 ≤ mm (Y S) (Y T) := mm_nonneg (Y_nonneg S) (Y_nonneg T)
  have hsupp : supp (mm (Y S) (Y T)) = S.1 ∩ T.1 := by
    rw [supp_mm (Y_nonneg S) (Y_nonneg T), Y_supp S, Y_supp T]
  have hzne : mm (Y S) (Y T) ≠ 0 := by
    rw [ne_eq, ← supp_eq_empty, hsupp]
    exact hne
  have h1 : S.1 ⊆ S.1 ∩ T.1 := by
    have := Y_min S _ hzK hznn hzne (by rw [hsupp]; exact Finset.inter_subset_left)
    rwa [hsupp] at this
  have h2 : T.1 ⊆ S.1 ∩ T.1 := by
    have := Y_min T _ hzK hznn hzne (by rw [hsupp]; exact Finset.inter_subset_right)
    rwa [hsupp] at this
  apply h
  apply Subtype.ext
  apply Finset.Subset.antisymm
  · intro i hi
    exact (Finset.mem_inter.mp (h1 hi)).2
  · intro i hi
    exact (Finset.mem_inter.mp (h2 hi)).1

lemma Y_pos {S : MinIdx K} {i : Fin N} (hi : i ∈ S.1) : 0 < Y S i := by
  have h1 : i ∈ supp (Y S) := by rw [Y_supp S]; exact hi
  exact lt_of_le_of_ne (Y_nonneg S i) (Ne.symm (mem_supp.mp h1))

lemma Y_eq_zero {S : MinIdx K} {i : Fin N} (hi : i ∉ S.1) : Y S i = 0 := by
  by_contra h
  exact hi (by rw [← Y_supp S]; exact mem_supp.mpr h)



variable {K : Submodule ℝ (Fin N → ℝ)}

lemma exists_min_subset (hK : ∀ x ∈ K, pp x ∈ K) {T : Finset (Fin N)}
    (hT : ∃ x ∈ K, 0 ≤ x ∧ x ≠ 0 ∧ supp x = T) : ∃ S : MinIdx K, S.1 ⊆ T := by
  have key : ∀ c, ∀ T : Finset (Fin N), T.card = c →
      (∃ x ∈ K, 0 ≤ x ∧ x ≠ 0 ∧ supp x = T) → ∃ S : MinIdx K, S.1 ⊆ T := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro T hTc hT
      by_cases hmin : IsMinSupp (K := K) T
      · exact ⟨⟨T, hmin⟩, Finset.Subset.refl T⟩
      · obtain ⟨x, hxK, hxnn, hxne, hxT⟩ := hT
        have hnot : ¬ (∀ z ∈ K, 0 ≤ z → z ≠ 0 → supp z ⊆ T → T ⊆ supp z) := by
          intro h
          exact hmin ⟨x, hxK, hxnn, hxne, hxT, h⟩
        push_neg at hnot
        obtain ⟨z, hzK, hznn, hzne, hzsub, hzT⟩ := hnot
        have hne : supp z ≠ T := by
          intro heq
          exact hzT (heq ▸ Finset.Subset.refl _)
        have hssub : supp z ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hzsub, hne⟩
        have hlt : (supp z).card < c := by
          rw [← hTc]
          exact Finset.card_lt_card hssub
        obtain ⟨S', hS'⟩ := ih _ hlt (supp z) rfl ⟨z, hzK, hznn, hzne, rfl⟩
        exact ⟨S', hS'.trans hzsub⟩
  exact key _ _ rfl hT

lemma mem_span_Y (hK : ∀ x ∈ K, pp x ∈ K) :
    ∀ x ∈ K, x ∈ Submodule.span ℝ (Set.range (Y (K := K))) := by
  have key : ∀ c, ∀ y ∈ K, 0 ≤ y → (supp y).card = c →
      y ∈ Submodule.span ℝ (Set.range (Y (K := K))) := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro y hyK hynn hyc
      by_cases hy0 : y = 0
      · rw [hy0]
        exact Submodule.zero_mem _
      · obtain ⟨S, hSsub⟩ := exists_min_subset hK ⟨y, hyK, hynn, hy0, rfl⟩
        have hSne : S.1.Nonempty := Y_nonempty S
        have hYpos : ∀ i ∈ S.1, 0 < Y S i := by
          intro i hi
          have h1 : i ∈ supp (Y S) := by rw [Y_supp S]; exact hi
          have h2 : 0 ≤ Y S i := Y_nonneg S i
          exact lt_of_le_of_ne h2 (Ne.symm (mem_supp.mp h1))
        set q := S.1.inf' hSne (fun i => y i / Y S i) with hqdef
        have hqle : ∀ i ∈ S.1, q ≤ y i / Y S i := fun i hi => Finset.inf'_le _ hi
        have hqnn : 0 ≤ q := by
          rw [hqdef]
          exact Finset.le_inf' hSne _ (fun i hi => div_nonneg (hynn i) (Y_nonneg S i))
        obtain ⟨i0, hi0, hi0eq⟩ := Finset.exists_mem_eq_inf' hSne (fun i => y i / Y S i)
        have hyi0 : 0 < Y S i0 := hYpos i0 hi0
        have hzK : y - q • Y S ∈ K := K.sub_mem hyK (K.smul_mem _ (Y_mem S))
        have hznn : 0 ≤ y - q • Y S := by
          intro i
          rw [Pi.sub_apply, Pi.smul_apply]
          by_cases hi : i ∈ S.1
          · have h1 : q ≤ y i / Y S i := hqle i hi
            have h2 : 0 < Y S i := hYpos i hi
            have h3 : q * Y S i ≤ y i := by
              have h4 := mul_le_mul_of_nonneg_right h1 (le_of_lt h2)
              rwa [div_mul_cancel₀] at h4
              exact ne_of_gt h2
            change (0 : ℝ) ≤ y i - q • Y S i
            rw [smul_eq_mul]
            linarith
          · have h0 : Y S i = 0 := by
              by_contra h
              exact hi (by rw [← Y_supp S]; exact mem_supp.mpr h)
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero]
            simpa using hynn i
        have hzi0 : (y - q • Y S) i0 = 0 := by
          have hq : q = y i0 / Y S i0 := by rw [hqdef, hi0eq]
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hq, div_mul_cancel₀ _ (ne_of_gt hyi0), sub_self]
        have hzlt : (supp (y - q • Y S)).card < c := by
          have hsub : supp (y - q • Y S) ⊆ supp y := by
            intro i hi
            rw [mem_supp] at hi ⊢
            intro h0
            apply hi
            rw [Pi.sub_apply, Pi.smul_apply, h0]
            by_cases hiS : i ∈ S.1
            · have h1 := hSsub hiS
              rw [mem_supp] at h1
              exact absurd h0 h1
            · have hYS : Y S i = 0 := by
                by_contra h
                exact hiS (by rw [← Y_supp S]; exact mem_supp.mpr h)
              rw [smul_eq_mul, hYS, mul_zero, sub_zero]
          have hproper : supp (y - q • Y S) ⊂ supp y := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
            intro heq
            have hmem : i0 ∈ supp (y - q • Y S) := by rw [heq]; exact hSsub hi0
            rw [mem_supp] at hmem
            exact hmem hzi0
          rw [← hyc]
          exact Finset.card_lt_card hproper
        have hzmem := ih _ hzlt (y - q • Y S) hzK hznn rfl
        have hydecomp : y = (y - q • Y S) + q • Y S := by abel
        rw [hydecomp]
        exact Submodule.add_mem _ hzmem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩))
  intro x hxK
  have hpp : pp x ∈ K := hK x hxK
  have hnn : nn x ∈ K := by
    have h := hK (-x) (K.neg_mem hxK)
    rwa [← nn_eq_pp_neg] at h
  rw [← sub_pp_nn x]
  exact Submodule.sub_mem _ (key _ (pp x) hpp (pp_nonneg x) rfl) (key _ (nn x) hnn (nn_nonneg x) rfl)

lemma span_Y_eq (hK : ∀ x ∈ K, pp x ∈ K) :
    Submodule.span ℝ (Set.range (Y (K := K))) = K := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    exact Y_mem S
  · intro x hx
    exact mem_span_Y hK x hx

lemma linearIndependent_Y (hK : ∀ x ∈ K, pp x ∈ K) : LinearIndependent ℝ (Y (K := K)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨k, hk⟩ := (Y_nonempty i)
  have hk' : Y i k ≠ 0 := mem_supp.mp (by rw [Y_supp i]; exact hk)
  have h := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · rcases smul_eq_zero.mp h with h0 | h0
    · exact h0
    · exact absurd h0 hk'
  · intro j hj hji
    have hd : Disjoint (supp (Y j)) (supp (Y i)) := by
      rw [Y_supp j, Y_supp i]
      exact disjoint_supp hK j i hji
    have hk2 : k ∈ supp (Y i) := by rw [Y_supp i]; exact hk
    have hknot : k ∉ supp (Y j) := (Finset.disjoint_right.mp hd) hk2
    have h0 : Y j k = 0 := by
      by_contra h'
      exact hknot (mem_supp.mpr h')
    simp [h0]
  · intro hnot
    exact absurd hi hnot

lemma finrank_eq_card (hK : ∀ x ∈ K, pp x ∈ K) :
    Module.finrank ℝ K = Nat.card (MinIdx K) := by
  letI : Fintype (MinIdx K) := Fintype.ofFinite _
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range (Y (K := K)))) = Fintype.card (MinIdx K) :=
    finrank_span_eq_card (linearIndependent_Y hK)
  rw [span_Y_eq hK] at h2
  rw [h2, Nat.card_eq_fintype_card]



variable {G : Matrix (Fin N) (Fin N) ℝ}

lemma two_le_card_supp (hdiag : ∀ i, 0 < G i i)
    (S : MinIdx (LinearMap.ker G.mulVecLin)) : 2 ≤ S.1.card := by
  obtain ⟨i, hi⟩ := Y_nonempty S
  by_contra hlt
  have hle1 : S.1.card ≤ 1 := by omega
  have huniq : ∀ a ∈ S.1, ∀ b ∈ S.1, a = b := Finset.card_le_one.mp hle1
  have hsing : S.1 = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => huniq j hj i hi⟩
  have hY : Y S = (Y S i) • (Pi.single i 1 : Fin N → ℝ) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · have hkS : k ∉ S.1 := by rw [hsing]; simp [hk]
      have h0 : Y S k = 0 := by
        by_contra h'
        exact hkS (by rw [← Y_supp S]; exact mem_supp.mpr h')
      simp [hk, h0]
  have hmem : G *ᵥ Y S = 0 := by
    have := LinearMap.mem_ker.mp (Y_mem S)
    rwa [Matrix.mulVecLin_apply] at this
  have hcoord : (G *ᵥ Y S) i = 0 := by rw [hmem]; simp
  rw [hY, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hcoord
  have hsingle : (G *ᵥ (Pi.single i 1 : Fin N → ℝ)) i = G i i := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  rw [hsingle] at hcoord
  have hYi : Y S i ≠ 0 := by
    have h1 : i ∈ supp (Y S) := by rw [Y_supp S]; exact hi
    exact mem_supp.mp h1
  rcases mul_eq_zero.mp hcoord with h | h
  · exact hYi h
  · exact absurd h (ne_of_gt (hdiag i))

lemma two_mul_card_le (hG : G.PosSemidef) (hoff : ∀ i j, i ≠ j → G i j ≤ 0)
    (hdiag : ∀ i, 0 < G i i) : 2 * Nat.card (MinIdx (LinearMap.ker G.mulVecLin)) ≤ N := by
  have hK : ∀ x ∈ LinearMap.ker G.mulVecLin, pp x ∈ LinearMap.ker G.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [Matrix.mulVecLin_apply] at hx ⊢
    exact mulVec_pp hG hoff hx
  letI : Fintype (MinIdx (LinearMap.ker G.mulVecLin)) := Fintype.ofFinite _
  have hsum : (∑ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card) =
      ((Finset.univ : Finset (MinIdx (LinearMap.ker G.mulVecLin))).biUnion fun S => S.1).card := by
    rw [Finset.card_biUnion]
    intro S _ T _ h
    exact disjoint_supp hK S T h
  rw [Nat.card_eq_fintype_card]
  calc 2 * Fintype.card (MinIdx (LinearMap.ker G.mulVecLin))
      = ∑ _S : MinIdx (LinearMap.ker G.mulVecLin), (2 : ℕ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact Nat.mul_comm _ _
    _ ≤ ∑ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card :=
        Finset.sum_le_sum (fun S _ => two_le_card_supp hdiag S)
    _ = _ := hsum
    _ ≤ N := by
        simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.biUnion fun S : MinIdx (LinearMap.ker G.mulVecLin) => S.1))

lemma row_neg {G : Matrix (Fin N) (Fin N) ℝ} (hstrict : ∀ i j, i ≠ j → G i j < 0)
    (S T : MinIdx (LinearMap.ker G.mulVecLin)) (hd : Disjoint S.1 T.1) {i : Fin N}
    (hi : i ∈ S.1) : ∑ j, G i j * Y T j < 0 := by
  have h := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun j => G i j * Y T j) (g := fun _ => (0 : ℝ)) ?_ ?_
  · simpa using h
  · intro j _
    by_cases hj : j ∈ T.1
    · have h1 : G i j < 0 := hstrict i j (by rintro rfl; exact Finset.disjoint_left.mp hd hi hj)
      have h2 : 0 < Y T j := Y_pos hj
      exact le_of_lt (mul_neg_of_neg_of_pos h1 h2)
    · rw [Y_eq_zero hj, mul_zero]
  · obtain ⟨j0, hj0⟩ := Y_nonempty T
    refine ⟨j0, Finset.mem_univ _, ?_⟩
    have h1 : G i j0 < 0 := hstrict i j0 (by rintro rfl; exact Finset.disjoint_left.mp hd hi hj0)
    have h2 : 0 < Y T j0 := Y_pos hj0
    exact mul_neg_of_neg_of_pos h1 h2

lemma card_minIdx_le_one {G : Matrix (Fin N) (Fin N) ℝ}
    (hK : ∀ x ∈ LinearMap.ker G.mulVecLin, pp x ∈ LinearMap.ker G.mulVecLin)
    (hstrict : ∀ i j, i ≠ j → G i j < 0) :
    Nat.card (MinIdx (LinearMap.ker G.mulVecLin)) ≤ 1 := by
  by_contra hle
  rw [not_le] at hle
  letI : Fintype (MinIdx (LinearMap.ker G.mulVecLin)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hle
  have hnonempty : Nonempty (MinIdx (LinearMap.ker G.mulVecLin)) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S⟩ := hnonempty
  obtain ⟨T, hTS⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card (MinIdx (LinearMap.ker G.mulVecLin))) S
  have hd : Disjoint S.1 T.1 := disjoint_supp hK S T hTS.symm
  have hYT : G *ᵥ Y T = 0 := by
    have := LinearMap.mem_ker.mp (Y_mem T)
    rwa [Matrix.mulVecLin_apply] at this
  have hB : Y S ⬝ᵥ G *ᵥ Y T = 0 := by rw [hYT]; simp
  have hBneg : Y S ⬝ᵥ G *ᵥ Y T < 0 := by
    simp only [dotProduct, mulVec]
    have h := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun i => Y S i * ∑ j, G i j * Y T j) (g := fun _ => (0 : ℝ)) ?_ ?_
    · simpa using h
    · intro i _
      by_cases hi : i ∈ S.1
      · exact le_of_lt (mul_neg_of_pos_of_neg (Y_pos hi) (row_neg hstrict S T hd hi))
      · rw [Y_eq_zero hi, zero_mul]
    · obtain ⟨i0, hi0⟩ := Y_nonempty S
      exact ⟨i0, Finset.mem_univ _, mul_neg_of_pos_of_neg (Y_pos hi0) (row_neg hstrict S T hd hi0)⟩
  linarith

theorem card_le_two_rank (hG : G.PosSemidef) (hoff : ∀ i j, i ≠ j → G i j ≤ 0)
    (hdiag : ∀ i, 0 < G i i) : N ≤ 2 * G.rank := by
  have hK : ∀ x ∈ LinearMap.ker G.mulVecLin, pp x ∈ LinearMap.ker G.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [Matrix.mulVecLin_apply] at hx ⊢
    exact mulVec_pp hG hoff hx
  have hcount := two_mul_card_le hG hoff hdiag
  have hfr := finrank_eq_card (K := LinearMap.ker G.mulVecLin) hK
  rw [← hfr] at hcount
  have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  have hpi : Module.finrank ℝ (Fin N → ℝ) = N := by simp
  rw [hpi] at hrn
  have hrank : G.rank = Module.finrank ℝ (LinearMap.range G.mulVecLin) := rfl
  rw [hrank]
  omega



variable {G : Matrix (Fin N) (Fin N) ℝ}

lemma mulVec_single_apply (a b : Fin N) :
    (G *ᵥ (Pi.single b 1 : Fin N → ℝ)) a = G a b := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single b]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hjb
    rw [Pi.single_eq_of_ne hjb, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

lemma single_dotProduct_single (a b : Fin N) :
    (Pi.single a 1 : Fin N → ℝ) ⬝ᵥ G *ᵥ (Pi.single b 1 : Fin N → ℝ) = G a b := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_mul]
    exact mulVec_single_apply a b
  · intro i _ hia
    rw [Pi.single_eq_of_ne hia, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem eq_zero_or_neg (hG : G.PosSemidef) (hoff : ∀ i j, i ≠ j → G i j ≤ 0)
    (hdiag : ∀ i, 0 < G i i) (hdiageq : ∀ i j, G i i = G j j) (hN : N = 2 * G.rank) :
    ∀ i j, i ≠ j → G i j = 0 ∨ G i j = - G i i := by
  have hK : ∀ x ∈ LinearMap.ker G.mulVecLin, pp x ∈ LinearMap.ker G.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [Matrix.mulVecLin_apply] at hx ⊢
    exact mulVec_pp hG hoff hx
  letI : Fintype (MinIdx (LinearMap.ker G.mulVecLin)) := Fintype.ofFinite _
  have hsum : (∑ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card) =
      ((Finset.univ : Finset (MinIdx (LinearMap.ker G.mulVecLin))).biUnion fun S => S.1).card := by
    rw [Finset.card_biUnion]
    intro S _ T _ h
    exact disjoint_supp hK S T h
  have hfr := finrank_eq_card (K := LinearMap.ker G.mulVecLin) hK
  have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  have hpi : Module.finrank ℝ (Fin N → ℝ) = N := by simp
  have hrank : G.rank = Module.finrank ℝ (LinearMap.range G.mulVecLin) := rfl
  have hsymT : Gᵀ = G := transpose_of_posSemidef hG
  have hsymm : ∀ i j, G i j = G j i := by
    intro i j
    calc G i j = Gᵀ j i := rfl
      _ = G j i := by rw [hsymT]
  have hN2 : N = 2 * Fintype.card (MinIdx (LinearMap.ker G.mulVecLin)) := by
    have hkr : Module.finrank ℝ (LinearMap.ker G.mulVecLin) =
        Fintype.card (MinIdx (LinearMap.ker G.mulVecLin)) := by
      rw [hfr, Nat.card_eq_fintype_card]
    have hran : Module.finrank ℝ (LinearMap.range G.mulVecLin) = G.rank := hrank.symm
    omega
  have hle : (∑ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card) ≤ N := by
    rw [hsum]
    simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.biUnion fun S : MinIdx (LinearMap.ker G.mulVecLin) => S.1))
  have hge : 2 * Fintype.card (MinIdx (LinearMap.ker G.mulVecLin)) ≤
      ∑ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card := by
    calc 2 * Fintype.card (MinIdx (LinearMap.ker G.mulVecLin))
        = ∑ _S : MinIdx (LinearMap.ker G.mulVecLin), (2 : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact Nat.mul_comm _ _
      _ ≤ ∑ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card :=
          Finset.sum_le_sum fun S _ => two_le_card_supp hdiag S
  have hunion : (Finset.univ.biUnion fun S : MinIdx (LinearMap.ker G.mulVecLin) => S.1) = Finset.univ := by
    have hcard : (Finset.univ.biUnion fun S : MinIdx (LinearMap.ker G.mulVecLin) => S.1).card =
        Fintype.card (Fin N) := by
      rw [Fintype.card_fin, ← hsum]
      omega
    exact Finset.eq_univ_of_card _ hcard
  have hcard2 : ∀ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card = 2 := by
    intro S
    by_contra h
    have h3 : 3 ≤ S.1.card := by
      have := two_le_card_supp hdiag S
      omega
    have hlt : (∑ _S : MinIdx (LinearMap.ker G.mulVecLin), (2 : ℕ)) <
        ∑ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card := by
      apply Finset.sum_lt_sum
      · intro S _
        exact two_le_card_supp hdiag S
      · exact ⟨S, Finset.mem_univ _, h3⟩
    have heq2 : (∑ _S : MinIdx (LinearMap.ker G.mulVecLin), (2 : ℕ)) =
        2 * Fintype.card (MinIdx (LinearMap.ker G.mulVecLin)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact Nat.mul_comm _ _
    rw [heq2] at hlt
    have hle' : ∑ S : MinIdx (LinearMap.ker G.mulVecLin), S.1.card ≤
        2 * Fintype.card (MinIdx (LinearMap.ker G.mulVecLin)) := by omega
    exact absurd hlt (not_lt.mpr hle')
  have hpair_inner : ∀ (S : MinIdx (LinearMap.ker G.mulVecLin)), S.1.card = 2 →
      ∃ a b, a ≠ b ∧ S.1 = {a, b} ∧ G a b = - G a a := by
    intro S hS
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS
    refine ⟨a, b, hab, hSab, ?_⟩
    have hYa : 0 < Y S a := Y_pos (by rw [hSab]; simp)
    have hYb : 0 < Y S b := Y_pos (by rw [hSab]; simp)
    have hmem : G *ᵥ Y S = 0 := by
      have := LinearMap.mem_ker.mp (Y_mem S)
      rwa [Matrix.mulVecLin_apply] at this
    have h1 : G a a * Y S a + G a b * Y S b = 0 := by
      have h := congrFun hmem a
      rw [Pi.zero_apply, mulVec] at h
      have h' : ∑ x ∈ ({a, b} : Finset (Fin N)), G a x * Y S x = 0 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by
          have hxS : x ∉ S.1 := by
            intro hx'
            exact hx (by rwa [hSab] at hx')
          rw [Y_eq_zero hxS, mul_zero])]
        exact h
      rwa [Finset.sum_pair hab] at h'
    have h2 : G b a * Y S a + G b b * Y S b = 0 := by
      have h := congrFun hmem b
      rw [Pi.zero_apply, mulVec] at h
      have h' : ∑ x ∈ ({a, b} : Finset (Fin N)), G b x * Y S x = 0 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by
          have hxS : x ∉ S.1 := by
            intro hx'
            exact hx (by rwa [hSab] at hx')
          rw [Y_eq_zero hxS, mul_zero])]
        exact h
      rwa [Finset.sum_pair hab] at h'
    rw [hsymm b a, hdiageq b a] at h2
    have h1' : G a a * Y S a = -G a b * Y S b := by linarith
    have h2' : G a a * Y S b = -G a b * Y S a := by linarith
    have h3 : G a a * (Y S a) ^ 2 = -G a b * (Y S b * Y S a) := by
      calc G a a * (Y S a) ^ 2 = (G a a * Y S a) * Y S a := by ring
        _ = (-G a b * Y S b) * Y S a := by rw [h1']
        _ = -G a b * (Y S b * Y S a) := by ring
    have h4 : G a a * (Y S b) ^ 2 = -G a b * (Y S a * Y S b) := by
      calc G a a * (Y S b) ^ 2 = (G a a * Y S b) * Y S b := by ring
        _ = (-G a b * Y S a) * Y S b := by rw [h2']
        _ = -G a b * (Y S a * Y S b) := by ring
    have h5 : (Y S a) ^ 2 = (Y S b) ^ 2 := by
      have h6 : G a a * ((Y S a) ^ 2 - (Y S b) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h6 with h | h
      · exact absurd h (ne_of_gt (hdiag a))
      · linarith
    have h7 : Y S a = Y S b := by nlinarith [hYa, hYb, h5]
    have h8 : (G a a + G a b) * Y S a = 0 := by
      rw [← h7] at h1'
      linarith
    rcases mul_eq_zero.mp h8 with h | h
    · linarith
    · exact absurd h (ne_of_gt hYa)
  intro i j hij
  obtain ⟨S, hiS⟩ : ∃ S : MinIdx (LinearMap.ker G.mulVecLin), i ∈ S.1 := by
    have hmem : i ∈ (Finset.univ.biUnion fun S : MinIdx (LinearMap.ker G.mulVecLin) => S.1) := by
      rw [hunion]
      exact Finset.mem_univ i
    obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨S, hS⟩
  obtain ⟨a, b, hab, hSab, hinner⟩ := hpair_inner S (hcard2 S)
  have hia : i = a ∨ i = b := by
    have h : i ∈ ({a, b} : Finset (Fin N)) := by rw [← hSab]; exact hiS
    simpa using h
  have hsymij : G i j = G j i := hsymm i j
  by_cases hmem : j ∈ S.1
  · have hcases : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
      have hi : i ∈ ({a, b} : Finset (Fin N)) := by rw [← hSab]; exact hiS
      have hj : j ∈ ({a, b} : Finset (Fin N)) := by rw [← hSab]; exact hmem
      simp at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · exact Or.inl ⟨hi, hj⟩
      · exact Or.inr ⟨hi, hj⟩
      · exact absurd (hi.trans hj.symm) hij
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact Or.inr hinner
    · rw [h1, h2]
      exact Or.inr (by rw [hsymm b a, hinner, hdiageq a b])
  · have hja : j ≠ a := by
      rintro rfl
      exact hmem (by rw [hSab]; simp)
    have hjb : j ≠ b := by
      rintro rfl
      exact hmem (by rw [hSab]; simp)
    have huq : (Pi.single a 1 + Pi.single b 1 : Fin N → ℝ) ⬝ᵥ
        G *ᵥ (Pi.single a 1 + Pi.single b 1 : Fin N → ℝ) = 0 := by
      simp only [mulVec_add, dotProduct_add, add_dotProduct]
      rw [single_dotProduct_single, single_dotProduct_single, single_dotProduct_single,
        single_dotProduct_single]
      rw [hsymm b a, hinner, hdiageq b a]
      ring
    have hGu : G *ᵥ (Pi.single a 1 + Pi.single b 1 : Fin N → ℝ) = 0 := by
      have h := (hG.dotProduct_mulVec_zero_iff (x := Pi.single a 1 + Pi.single b 1)).mp ?_
      · exact h
      · simpa using huq
    have hcoord : (G *ᵥ (Pi.single a 1 + Pi.single b 1 : Fin N → ℝ)) j = 0 := by
      rw [hGu]
      simp
    rw [mulVec_add, Pi.add_apply, mulVec_single_apply, mulVec_single_apply] at hcoord
    have h1 : G j a ≤ 0 := hoff j a hja
    have h2 : G j b ≤ 0 := hoff j b hjb
    have h3 : G j a = 0 := by linarith
    have h4 : G j b = 0 := by linarith
    rw [hsymij]
    rcases hia with h | h
    · rw [h]; exact Or.inl h3
    · rw [h]; exact Or.inl h4



abbrev pairIdx (m : ℕ) : Type := { p : Fin m × Fin m // p.1 ≤ p.2 }

def symmSubmodule (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := { M | Mᵀ = M }
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Matrix.transpose_add, hx, hy]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Matrix.transpose_smul, hx]

noncomputable def toPair (m : ℕ) (M : symmSubmodule m) : pairIdx m → ℝ :=
  fun p => M.1 p.1.1 p.1.2

lemma transpose_eq_self_of_comm {m : ℕ} {g : Fin m → Fin m → ℝ} (h : ∀ i j, g i j = g j i) :
    (fun i j => g i j)ᵀ = fun i j => g i j := by
  ext i j
  exact h j i

noncomputable def ofPair (m : ℕ) (f : pairIdx m → ℝ) : symmSubmodule m :=
  ⟨fun i j => f ⟨(min i j, max i j), min_le_max⟩, by
    apply transpose_eq_self_of_comm
    intro i j
    exact congrArg f (Subtype.ext (Prod.ext (min_comm i j) (max_comm i j)))⟩

noncomputable def symmEquiv (m : ℕ) : symmSubmodule m ≃ₗ[ℝ] (pairIdx m → ℝ) where
  toFun := toPair m
  map_add' := fun x y => rfl
  map_smul' := fun c x => rfl
  invFun := ofPair m
  left_inv := by
    intro M
    apply Subtype.ext
    ext i j
    simp only [toPair, ofPair]
    by_cases h : i ≤ j
    · rw [min_eq_left h, max_eq_right h]
    · have h' : j ≤ i := (not_le.mp h).le
      rw [min_eq_right h', max_eq_left h']
      have hM : M.1ᵀ = M.1 := M.2
      have h1 := congrFun (congrFun hM i) j
      simpa using h1
  right_inv := by
    intro f
    funext p
    obtain ⟨⟨i, j⟩, h⟩ := p
    simp only [toPair, ofPair]
    have hp : (⟨(min i j, max i j), min_le_max⟩ : pairIdx m) = ⟨(i, j), h⟩ := by
      apply Subtype.ext
      simp [min_eq_left h, max_eq_right h]
    exact congrArg f hp

lemma card_fiber (m : ℕ) (j : Fin m) : Fintype.card { i : Fin m // i ≤ j } = j.val + 1 := by
  have e : { i : Fin m // i ≤ j } ≃ Fin (j.val + 1) :=
    { toFun := fun i => ⟨i.1.val, by have := i.2; omega⟩
      invFun := fun k => ⟨⟨k.val, by have := k.isLt; omega⟩, by
        have := k.isLt
        show k.val ≤ j.val
        omega⟩
      left_inv := by
        intro i
        exact Subtype.ext (Fin.ext rfl)
      right_inv := by
        intro k
        exact Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

lemma card_pairIdx (m : ℕ) : Fintype.card (pairIdx m) = m * (m + 1) / 2 := by
  have e : pairIdx m ≃ Σ j : Fin m, { i : Fin m // i ≤ j } :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun p => ⟨(p.2.1, p.1), p.2.2⟩
      left_inv := by rintro ⟨⟨i, j⟩, h⟩; rfl
      right_inv := by rintro ⟨j, ⟨i, h⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have h : ∀ j : Fin m, Fintype.card { i : Fin m // i ≤ j } = j.val + 1 := card_fiber m
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) m]
  have htri : (∑ i ∈ Finset.range m, (i + 1)) = (∑ i ∈ Finset.range m, i) + m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    simp
  have h2 : (∑ i ∈ Finset.range m, (i + 1)) * 2 = m * (m + 1) := by
    rw [htri, add_mul, Finset.sum_range_id_mul_two]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one]
      ring
  exact Nat.eq_div_of_mul_eq_left (by norm_num) h2

lemma finrank_symm (m : ℕ) : Module.finrank ℝ (symmSubmodule m) = m * (m + 1) / 2 := by
  have h := LinearEquiv.finrank_eq (symmEquiv m)
  rw [h]
  rw [Module.finrank_pi]
  exact card_pairIdx m

noncomputable def traceOnSymm (m : ℕ) : symmSubmodule m →ₗ[ℝ] ℝ where
  toFun M := Matrix.trace M.1
  map_add' := by intro x y; simp [Matrix.trace_add]
  map_smul' := by intro c x; simp [Matrix.trace_smul]

lemma traceOnSymm_apply (m : ℕ) (M : symmSubmodule m) : traceOnSymm m M = Matrix.trace M.1 :=
  rfl

noncomputable def tracelessEquiv (m : ℕ) :
    tracelessSymm m ≃ₗ[ℝ] LinearMap.ker (traceOnSymm m) where
  toFun M := ⟨⟨M.1, M.2.1⟩, LinearMap.mem_ker.mpr M.2.2⟩
  invFun f := ⟨f.1.1, f.1.2, LinearMap.mem_ker.mp f.2⟩
  left_inv := by intro M; rfl
  right_inv := by intro f; rfl
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

lemma range_traceOnSymm_eq_top {m : ℕ} (hm : 0 < m) :
    LinearMap.range (traceOnSymm m) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  have hsymm : (y • Matrix.single (⟨0, hm⟩ : Fin m) ⟨0, hm⟩ (1 : ℝ))ᵀ =
      y • Matrix.single (⟨0, hm⟩ : Fin m) ⟨0, hm⟩ (1 : ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_single]
  refine ⟨⟨y • Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1, hsymm⟩, ?_⟩
  simp [traceOnSymm_apply, Matrix.trace_single_eq_same]

lemma finrank_traceless (m : ℕ) :
    Module.finrank ℝ (tracelessSymm m) = m * (m + 1) / 2 - 1 := by
  rw [LinearEquiv.finrank_eq (tracelessEquiv m)]
  rcases m with _ | k
  · haveI : Subsingleton (LinearMap.ker (traceOnSymm 0)) := inferInstance
    rw [Module.finrank_zero_of_subsingleton]
  · have hm : 0 < k + 1 := Nat.succ_pos k
    have hrn := LinearMap.finrank_range_add_finrank_ker (traceOnSymm (k + 1))
    rw [range_traceOnSymm_eq_top hm, finrank_top, Module.finrank_self] at hrn
    rw [finrank_symm] at hrn
    omega



variable {m n N : ℕ} {P : Fin N → Matrix (Fin m) (Fin m) ℝ}

lemma trace_detraced_mul (hm : 0 < m) (i j : Fin N)
    (hPi : Matrix.trace (P i) = (n : ℝ)) (hPj : Matrix.trace (P j) = (n : ℝ)) :
    Matrix.trace (detraced m n (P i) * detraced m n (P j)) =
      Matrix.trace (P i * P j) - (n : ℝ) ^ 2 / (m : ℝ) := by
  have hm0 : ((m : ℕ) : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact ne_of_gt h
  simp only [detraced]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.trace_sub, Matrix.trace_smul, hPi, hPj]
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  field_simp
  ring_nf
  field_simp
  ring

lemma trace_detraced_self (hm : 0 < m) (i : Fin N) (hPi : Matrix.trace (P i) = (n : ℝ))
    (hidem : P i * P i = P i) :
    Matrix.trace (detraced m n (P i) * detraced m n (P i)) = (n : ℝ) * ((m : ℝ) - n) / m := by
  have hm0 : ((m : ℕ) : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact ne_of_gt h
  rw [trace_detraced_mul hm i i hPi hPi, hidem, hPi]
  field_simp

noncomputable def toVec (A : Matrix (Fin m) (Fin m) ℝ) : EuclideanSpace ℝ (Fin m × Fin m) :=
  WithLp.toLp 2 (fun p : Fin m × Fin m => A p.1 p.2)

lemma toVec_inner (A B : Matrix (Fin m) (Fin m) ℝ) :
    inner ℝ (toVec A) (toVec B) = ∑ p : Fin m × Fin m, A p.1 p.2 * B p.1 p.2 := by
  rw [toVec, toVec, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma trace_mul_eq_sum (A B : Matrix (Fin m) (Fin m) ℝ) (hB : Bᵀ = B) :
    Matrix.trace (A * B) = ∑ p : Fin m × Fin m, A p.1 p.2 * B p.1 p.2 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  have h := congrFun (congrFun hB b) a
  simpa using h.symm

lemma eq_zero_of_trace_mul_self {A : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = A)
    (h : Matrix.trace (A * A) = 0) : A = 0 := by
  ext a b
  have h1 : ∑ i, ∑ j, A i j * A i j = 0 := by
    rw [← h]
    simpa only [Fintype.sum_prod_type] using (trace_mul_eq_sum A A hA).symm
  have hrow : ∀ i, ∑ j, A i j * A i j = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_self_nonneg (A i j)))).mp h1 i (Finset.mem_univ i)
  have hterm : A a b * A a b = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (A a j))).mp
      (hrow a) b (Finset.mem_univ b)
  exact mul_self_eq_zero.mp hterm

lemma detraced_symm (hP : ∀ i, (P i)ᵀ = P i) (i : Fin N) :
    (detraced m n (P i))ᵀ = detraced m n (P i) := by
  rw [detraced, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hP i]

lemma detraced_trace (hm : 0 < m) (hP : ∀ i, Matrix.trace (P i) = (n : ℝ)) (i : Fin N) :
    Matrix.trace (detraced m n (P i)) = 0 := by
  have hm0 : ((m : ℕ) : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact ne_of_gt h
  rw [detraced, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hP i, Fintype.card_fin,
    smul_eq_mul]
  field_simp
  ring


noncomputable def phi (m n : ℕ) {N : ℕ} (P : Fin N → Matrix (Fin m) (Fin m) ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun y := ∑ i, y i • detraced m n (P i)
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_eq_mul]
    rw [mul_smul]

lemma phi_apply {m n : ℕ} {N : ℕ} {P : Fin N → Matrix (Fin m) (Fin m) ℝ} (y : Fin N → ℝ) :
    phi m n P y = ∑ i, y i • detraced m n (P i) := rfl

lemma antipodal {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) {r : ℝ}
    (hAA : Matrix.trace (A * A) = r) (hBB : Matrix.trace (B * B) = r)
    (hAB : Matrix.trace (A * B) = -r) : B = -A := by
  have hs : Matrix.trace ((A + B) * (A + B)) = 0 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, hAA, hBB, hAB, Matrix.trace_mul_comm B A, hAB]
    ring
  have hsym : (A + B)ᵀ = A + B := by rw [Matrix.transpose_add, hA, hB]
  have hzero : A + B = 0 := eq_zero_of_trace_mul_self hsym hs
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact hzero

lemma exists_pair_fin {N : ℕ} (h : 2 ≤ N) : ∃ i j : Fin N, i ≠ j := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  intro heq
  have hv := congrArg Fin.val heq
  simp at hv

lemma one_le_half_mul_succ {m : ℕ} (hm : 1 ≤ m) : 1 ≤ m * (m + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  have h2 : 2 ≤ m * (m + 1) := by
    calc 2 = 1 * 2 := by norm_num
      _ ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
  omega

lemma three_le_half_mul_succ {m : ℕ} (hm : 2 ≤ m) : 3 ≤ m * (m + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  have h6 : 6 ≤ m * (m + 1) := by
    calc 6 = 2 * 3 := by norm_num
      _ ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
  omega


variable {m n N : ℕ}

theorem prove6_local (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hnlt : n < m)
    (P : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, (P i)ᵀ = P i ∧ P i * P i = P i ∧ Matrix.trace (P i) = (n : ℝ))
    (hinj : Function.Injective P) :
    (m * (m + 1) / 2 < N →
        ∃ i j, i ≠ j ∧
          ((n : ℝ) - Matrix.trace (P i * P j)) ≤ ((n : ℝ) * ((m : ℝ) - n)) / m) ∧
    (m * (m + 1) / 2 < N →
        (∀ i j, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) →
        N ≤ (m - 1) * (m + 2)) ∧
    (m * (m + 1) / 2 < N → orthoplexSubset m n P →
        (∀ i j, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) ∧
        (∃ i j, i ≠ j ∧
          ((n : ℝ) - Matrix.trace (P i * P j)) = ((n : ℝ) * ((m : ℝ) - n)) / m)) ∧
    (N = (m - 1) * (m + 2) →
        (∀ i j, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) →
        orthoplexSubset m n P) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnm0 : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hP1 : ∀ i, (P i)ᵀ = P i := fun i => (hP i).1
  have hP2 : ∀ i, P i * P i = P i := fun i => (hP i).2.1
  have hP3 : ∀ i, Matrix.trace (P i) = (n : ℝ) := fun i => (hP i).2.2
  have hv_symm : ∀ i, (detraced m n (P i))ᵀ = detraced m n (P i) := fun i => detraced_symm hP1 i
  have hnorm : ∀ i,
      Matrix.trace (detraced m n (P i) * detraced m n (P i)) = (n : ℝ) * ((m : ℝ) - n) / m :=
    fun i => trace_detraced_self hm i (hP3 i) (hP2 i)
  have hnorm_p : ∀ i,
      Matrix.trace (detraced m n (P i) * detraced m n (P i)) = ((n : ℝ) * ((m : ℝ) - n)) / m := by
    intro i; rw [hnorm i]
  have hkey : ∀ i j,
      Matrix.trace (detraced m n (P i) * detraced m n (P j)) =
        Matrix.trace (P i * P j) - (n : ℝ) ^ 2 / (m : ℝ) :=
    fun i j => trace_detraced_mul hm i j (hP3 i) (hP3 j)
  have hr2nn : (0 : ℝ) ≤ ((n : ℝ) * ((m : ℝ) - n)) / m := by
    apply div_nonneg _ (le_of_lt hm0)
    exact mul_nonneg (le_of_lt hn0) (by linarith)
  have hr2m : ((n : ℝ) * ((m : ℝ) - n)) / m = (n : ℝ) - (n : ℝ) ^ 2 / (m : ℝ) := by
    field_simp
  let G : Matrix (Fin N) (Fin N) ℝ := Matrix.gram ℝ (fun i => toVec (detraced m n (P i)))
  have hG : G.PosSemidef := Matrix.posSemidef_gram ℝ _
  have hGentry : ∀ i j, G i j =
      Matrix.trace (detraced m n (P i) * detraced m n (P j)) := by
    intro i j
    rw [show G i j = inner ℝ (toVec (detraced m n (P i))) (toVec (detraced m n (P j))) from Matrix.gram_apply _ i j]
    rw [toVec_inner, trace_mul_eq_sum _ _ (hv_symm j)]
  have hGdiag : ∀ i, G i i = ((n : ℝ) * ((m : ℝ) - n)) / m := by
    intro i; rw [hGentry i i, hnorm_p i]
  have hdiag : ∀ i, 0 < G i i := by
    intro i
    rw [hGdiag i]
    apply div_pos _ hm0
    apply mul_pos hn0
    have hlt : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnlt
    linarith
  have hoff : (∀ i j, i ≠ j →
      ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) →
      ∀ i j, i ≠ j → G i j ≤ 0 := by
    intro hpair i j hij
    rw [hGentry i j, hkey i j]
    have h1 := hpair i j hij
    rw [hr2m] at h1
    linarith
  have hdiageq : ∀ i j, G i i = G j j := by
    intro i j; rw [hGdiag i, hGdiag j]
  have hΦmem : ∀ y, phi m n P y ∈ tracelessSymm m := by
    intro y
    constructor
    · rw [phi_apply, Matrix.transpose_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.transpose_smul, hv_symm i]
    · rw [phi_apply, Matrix.trace_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [Matrix.trace_smul, detraced_trace hm hP3 i]
      ring
  have hker : LinearMap.ker G.mulVecLin = LinearMap.ker (phi m n P) := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hy
      have h1 : ∀ j, Matrix.trace (detraced m n (P j) * phi m n P y) = 0 := by
        intro j
        have hsum : Matrix.trace (detraced m n (P j) * phi m n P y) = ∑ i, y i * G j i := by
          rw [phi_apply, Finset.mul_sum, Matrix.trace_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.mul_smul, Matrix.trace_smul, ← hGentry j i, smul_eq_mul]
        rw [hsum]
        have h2 := congrFun hy j
        rw [mulVec, Pi.zero_apply] at h2
        calc ∑ i, y i * G j i = ∑ i, G j i * y i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
          _ = 0 := h2
      have h2 : Matrix.trace (phi m n P y * phi m n P y) = 0 := by
        nth_rewrite 1 [phi_apply]
        rw [Finset.sum_mul, Matrix.trace_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [Matrix.smul_mul, Matrix.trace_smul, h1 i, smul_zero]
      exact eq_zero_of_trace_mul_self (hΦmem y).1 h2
    · intro hy
      ext j k
      have hsum : (G *ᵥ y) j = Matrix.trace (detraced m n (P j) * phi m n P y) := by
        show (∑ i, G j i * y i) = Matrix.trace (detraced m n (P j) * phi m n P y)
        rw [show Matrix.trace (detraced m n (P j) * phi m n P y) =
            ∑ i, Matrix.trace (detraced m n (P j) * (y i • detraced m n (P i))) from by
          rw [phi_apply, Finset.mul_sum, Matrix.trace_sum]]
        apply Finset.sum_congr rfl
        intro i _
        rw [hGentry j i, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      rw [hsum, hy]
      simp
  have hrank : G.rank = Module.finrank ℝ (LinearMap.range (phi m n P)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (phi m n P)
    rw [hker] at h1
    have hpi : Module.finrank ℝ (Fin N → ℝ) = N := by simp
    have hrankdef : G.rank = Module.finrank ℝ (LinearMap.range G.mulVecLin) := rfl
    omega
  have hrankD : G.rank ≤ m * (m + 1) / 2 - 1 := by
    have hmono : Module.finrank ℝ (LinearMap.range (phi m n P)) ≤
        Module.finrank ℝ (tracelessSymm m) :=
      Submodule.finrank_mono (by rintro y ⟨z, rfl⟩; exact hΦmem z)
    have hfin := hrank.le.trans hmono
    rwa [finrank_traceless] at hfin
  have h2D : (m - 1) * (m + 2) = 2 * (m * (m + 1) / 2 - 1) := by
    have hev : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have h4 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
      rw [Nat.mul_comm 2, Nat.div_mul_cancel hev]
    have hA : 2 * (m * (m + 1) / 2 - 1) + 2 = m * (m + 1) := by
      rw [Nat.mul_sub, Nat.mul_one, h4]
      have h2 : 2 ≤ m * (m + 1) := by
        have h1 : 1 ≤ m := hm
        have h3 : 2 ≤ m + 1 := by omega
        calc 2 = 1 * 2 := by norm_num
          _ ≤ m * (m + 1) := Nat.mul_le_mul h1 h3
      omega
    have hB : (m - 1) * (m + 2) + 2 = m * (m + 1) := by
      cases m with
      | zero => exact absurd hm (by omega)
      | succ k =>
        rw [Nat.succ_sub_one]
        ring
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hN
    by_contra hex
    push_neg at hex
    have hstrict : ∀ i j, i ≠ j → G i j < 0 := by
      intro i j hij
      have h1 := hex i j hij
      have hrel : (n : ℝ) - Matrix.trace (P i * P j) = ((n : ℝ) * ((m : ℝ) - n)) / m - G i j := by
        rw [hGentry i j, hkey i j, hr2m]
        ring
      rw [hrel] at h1
      linarith
    have hK : ∀ x ∈ LinearMap.ker G.mulVecLin, pp x ∈ LinearMap.ker G.mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [Matrix.mulVecLin_apply] at hx ⊢
      exact mulVec_pp hG (fun i j hij => le_of_lt (hstrict i j hij)) hx
    have hle1 := card_minIdx_le_one hK hstrict
    have hfr := finrank_eq_card (K := LinearMap.ker G.mulVecLin) hK
    have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    have hpi : Module.finrank ℝ (Fin N → ℝ) = N := by simp
    have hrankdef : G.rank = Module.finrank ℝ (LinearMap.range G.mulVecLin) := rfl
    have hC1 : 1 ≤ m * (m + 1) / 2 := one_le_half_mul_succ hm
    have hNle : N ≤ m * (m + 1) / 2 := by omega
    omega
  · intro hN hpair
    have hoff' := hoff hpair
    have h1 := card_le_two_rank hG hoff' hdiag
    have h2 : 2 * G.rank ≤ 2 * (m * (m + 1) / 2 - 1) := by omega
    omega
  · intro hN horth
    have horth1 := horth.1
    have horth2 := horth.2
    constructor
    · intro i j hij
      have hrel : (n : ℝ) - Matrix.trace (P i * P j) = ((n : ℝ) * ((m : ℝ) - n)) / m - G i j := by
        rw [hGentry i j, hkey i j, hr2m]
        ring
      rw [hrel]
      have hle : G i j ≤ 0 := by
        rcases horth2 i j hij with h2 | h2
        · rw [hGentry i j]; exact le_of_eq h2
        · rw [hGentry i j, h2]
          linarith [hr2nn]
      linarith
    · have hex : ∃ i j, i ≠ j ∧ G i j = 0 := by
        by_contra h
        push_neg at h
        have hpair : ∀ i j, i ≠ j → G i j = -(((n : ℝ) * ((m : ℝ) - n)) / m) := by
          intro i j hij
          rcases horth2 i j hij with h2 | h2
          · exact absurd (by rw [hGentry i j]; exact h2) (h i j hij)
          · rw [hGentry i j]; exact h2
        rcases eq_or_lt_of_le hr2nn with hr0 | hrpos
        · have hN2 : 2 ≤ N := by
            have hC : 1 ≤ m * (m + 1) / 2 := one_le_half_mul_succ hm
            exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hC hN)
          obtain ⟨i, j, hij⟩ := exists_pair_fin hN2
          have h1 := hpair i j hij
          have h0 : G i j = 0 := by linarith
          exact h i j hij h0
        · have hstrict : ∀ i j, i ≠ j → G i j < 0 := by
            intro i j hij
            rw [hpair i j hij]
            linarith
          have hK : ∀ x ∈ LinearMap.ker G.mulVecLin, pp x ∈ LinearMap.ker G.mulVecLin := by
            intro x hx
            rw [LinearMap.mem_ker] at hx ⊢
            rw [Matrix.mulVecLin_apply] at hx ⊢
            exact mulVec_pp hG (fun i j hij => le_of_lt (hstrict i j hij)) hx
          have hle1 := card_minIdx_le_one hK hstrict
          have hfr := finrank_eq_card (K := LinearMap.ker G.mulVecLin) hK
          have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
          have hpi : Module.finrank ℝ (Fin N → ℝ) = N := by simp
          have hrankdef : G.rank = Module.finrank ℝ (LinearMap.range G.mulVecLin) := rfl
          have hC1 : 1 ≤ m * (m + 1) / 2 := one_le_half_mul_succ hm
          omega
      obtain ⟨i, j, hij, h0⟩ := hex
      refine ⟨i, j, hij, ?_⟩
      have hrel : (n : ℝ) - Matrix.trace (P i * P j) = ((n : ℝ) * ((m : ℝ) - n)) / m - G i j := by
        rw [hGentry i j, hkey i j, hr2m]
        ring
      rw [hrel, h0, sub_zero]
  · intro hN hpair
    have hoff' : ∀ i j, i ≠ j → G i j ≤ 0 := hoff hpair
    have hle := card_le_two_rank hG hoff' hdiag
    have hN2 : N = 2 * G.rank := by omega
    constructor
    · intro i
      rw [← hGentry i i]
      exact hGdiag i
    · intro i j hij
      rcases eq_zero_or_neg hG hoff' hdiag hdiageq hN2 i j hij with h | h
      · left
        rw [← hGentry i j]
        exact h
      · right
        rw [← hGentry i j, h, hGdiag i]

theorem prove6_all (m n N : ℕ) (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m)
    (P : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, (P i)ᵀ = P i ∧ P i * P i = P i ∧ Matrix.trace (P i) = (n : ℝ))
    (hinj : Function.Injective P) :
    (m * (m + 1) / 2 < N →
        ∃ i j, i ≠ j ∧
          ((n : ℝ) - Matrix.trace (P i * P j)) ≤ ((n : ℝ) * ((m : ℝ) - n)) / m) ∧
    (m * (m + 1) / 2 < N →
        (∀ i j, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) →
        N ≤ (m - 1) * (m + 2)) ∧
    (m * (m + 1) / 2 < N → orthoplexSubset m n P →
        (∀ i j, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) ∧
        (∃ i j, i ≠ j ∧
          ((n : ℝ) - Matrix.trace (P i * P j)) = ((n : ℝ) * ((m : ℝ) - n)) / m)) ∧
    (N = (m - 1) * (m + 2) →
        (∀ i j, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) →
        orthoplexSubset m n P) := by
  by_cases hnlt : n < m
  · exact prove6_local hm hn hnm hnlt P hP hinj
  · have hnm' : n = m := le_antisymm hnm (not_lt.mp hnlt)
    have hr0 : ((n : ℝ) * ((m : ℝ) - n)) / m = 0 := by
      rw [hnm']
      simp
    have hzero : ∀ i, detraced m n (P i) = 0 := by
      intro i
      have hsymm : (detraced m n (P i))ᵀ = detraced m n (P i) := detraced_symm (fun i => (hP i).1) i
      have htr : Matrix.trace (detraced m n (P i) * detraced m n (P i)) = 0 := by
        rw [trace_detraced_self hm i (hP i).2.2 (hP i).2.1, hnm']
        simp
      exact eq_zero_of_trace_mul_self hsymm htr
    have hPeq : ∀ i j, P i = P j := by
      intro i j
      have h1 : P i = ((n : ℝ) / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        have h := hzero i
        unfold detraced at h
        rwa [sub_eq_zero] at h
      have h2 : P j = ((n : ℝ) / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        have h := hzero j
        unfold detraced at h
        rwa [sub_eq_zero] at h
      rw [h1, h2]
    have hN1 : N ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ N := by omega
      obtain ⟨i, j, hij⟩ := exists_pair_fin h2
      exact hij (hinj (hPeq i j))
    have hC : 1 ≤ m * (m + 1) / 2 := one_le_half_mul_succ hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hN
      exfalso
      omega
    · intro hN _
      exfalso
      omega
    · intro hN _
      exfalso
      omega
    · intro hN _
      constructor
      · intro i
        simp [hzero i, hr0]
      · intro i j hij
        exact absurd (Fin.ext (by omega)) hij

theorem prove_claim_6 : Audit.A6764.claim_6 := by
  intro m n N hm hn hnm P hP hinj
  exact prove6_all m n N hm hn hnm P hP hinj

end Sub.S7621
