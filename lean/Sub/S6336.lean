import Audit.A4123
import Audit.A4123s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6336

open scoped Classical

private def toNatSet {n : ℕ} (S : Finset (Fin n)) : Finset ℕ :=
  S.image (fun x => x.val + 1)

private def toFinSet (n : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val + 1 ∈ S)

private lemma succ_val_inj {n : ℕ} : Function.Injective (fun x : Fin n => x.val + 1) := by
  intro x y h
  exact Fin.ext (Nat.succ.inj h)

private lemma mem_toNatSet {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    x.val + 1 ∈ toNatSet S ↔ x ∈ S := by
  simp only [toNatSet, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← succ_val_inj hxy]
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma toFinSet_toNatSet {n : ℕ} (S : Finset (Fin n)) :
    toFinSet n (toNatSet S) = S := by
  ext x
  simp only [toFinSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_toNatSet]

private lemma toNatSet_toFinSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Audit.A4123.initialN n) :
    toNatSet (toFinSet n S) = S := by
  ext y
  simp only [toNatSet, toFinSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have hmem := Finset.mem_Icc.mp (hS hy)
    refine ⟨⟨y - 1, by omega⟩, ?_, by dsimp only; omega⟩
    have : y - 1 + 1 = y := by omega
    rwa [this]

private lemma toNatSet_subset_initialN {n : ℕ} (S : Finset (Fin n)) :
    toNatSet S ⊆ Audit.A4123.initialN n := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  simp only [Audit.A4123.initialN, Finset.mem_Icc]
  omega

private lemma toNatSet_card {n : ℕ} (S : Finset (Fin n)) :
    (toNatSet S).card = S.card :=
  Finset.card_image_of_injective S succ_val_inj

private lemma toNatSet_mem_layer {n k : ℕ} (S : Finset (Fin n)) :
    toNatSet S ∈ Audit.A4123.layer (Audit.A4123.initialN n) k ↔
      S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
  simp only [Audit.A4123.layer, Finset.mem_powersetCard, toNatSet_card, Finset.subset_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨toNatSet_subset_initialN S, h⟩⟩

private lemma toNatSet_inter {n : ℕ} (A B : Finset (Fin n)) :
    toNatSet (A ∩ B) = toNatSet A ∩ toNatSet B :=
  Finset.image_inter _ _ succ_val_inj

private lemma toNatSet_nonempty_inter {n : ℕ} (A B : Finset (Fin n)) :
    ¬ Disjoint (toNatSet A) (toNatSet B) ↔ (A ∩ B).Nonempty := by
  rw [Finset.not_disjoint_iff_nonempty_inter, ← toNatSet_inter, toNatSet, Finset.image_nonempty]

private lemma toNatSet_mem_hitX {n k i : ℕ} (R : Finset (Fin n)) :
    toNatSet R ∈ Audit.A4123.hitX n k i ↔ R ∈ Audit.A4123s4.familyR n k i := by
  simp only [Audit.A4123.hitX, Audit.A4123s4.familyR, Finset.mem_filter, toNatSet_mem_layer]
  refine and_congr_right fun _ => ?_
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨y, hyR, hyI⟩
    obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hyR
    simp only [Audit.A4123.initialN, Finset.mem_Icc] at hyI
    exact ⟨x, hxR, by omega⟩
  · rintro ⟨x, hxR, hxi⟩
    refine ⟨x.val + 1, (mem_toNatSet R x).mpr hxR, ?_⟩
    simp only [Audit.A4123.initialN, Finset.mem_Icc]
    omega

private lemma beforeX_iff_lexLt {n k : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = k) (hB : B.card = k) :
    Audit.A4123.beforeX (toNatSet A) (toNatSet B) ↔ Audit.A4123s4.lexLt A B := by
  constructor
  · rintro ⟨x, hxA, hxB, hlt⟩
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hxA
    have haB : a ∉ B := fun h => hxB ((mem_toNatSet B a).mpr h)
    have hAB : (A \ B).Nonempty := ⟨a, Finset.mem_sdiff.mpr ⟨haA, haB⟩⟩
    have hBA : (B \ A).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have heq : B = A := Finset.eq_of_subset_of_card_le hempty (by omega)
      exact haB (heq ▸ haA)
    refine ⟨hAB, hBA, a, Finset.mem_sdiff.mpr ⟨haA, haB⟩, fun b hb => ?_⟩
    obtain ⟨hbB, hbA⟩ := Finset.mem_sdiff.mp hb
    by_contra hle
    have hle' : b.val ≤ a.val := Nat.le_of_not_lt hle
    rcases lt_or_eq_of_le hle' with hlt_ba | heq_ba
    · have hiff := hlt (b.val + 1) (by omega)
      have hb_in : b.val + 1 ∈ toNatSet B := (mem_toNatSet B b).mpr hbB
      exact hbA ((mem_toNatSet A b).mp (hiff.mpr hb_in))
    · exact haB (Fin.ext heq_ba ▸ hbB)
  · rintro ⟨hAB, _, a, ha, hmin⟩
    let a0 := (A \ B).min' hAB
    have ha0_mem : a0 ∈ A \ B := Finset.min'_mem (A \ B) hAB
    obtain ⟨ha0A, ha0B⟩ := Finset.mem_sdiff.mp ha0_mem
    have ha0_le_a : a0 ≤ a := Finset.min'_le (A \ B) a ha
    refine ⟨a0.val + 1, (mem_toNatSet A a0).mpr ha0A, fun h => ha0B ((mem_toNatSet B a0).mp h), ?_⟩
    intro i hi
    constructor
    · intro hiA
      obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hiA
      have hy_lt : y < a0 := Fin.lt_def.mpr (by omega)
      have hyB : y ∈ B := by
        by_contra hy_notB
        exact (not_lt.mpr (Finset.min'_le (A \ B) y (Finset.mem_sdiff.mpr ⟨hyA, hy_notB⟩))) hy_lt
      exact (mem_toNatSet B y).mpr hyB
    · intro hiB
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hiB
      have hy_lt : y < a := lt_of_lt_of_le (Fin.lt_def.mpr (by omega)) ha0_le_a
      have hyA : y ∈ A := by
        by_contra hy_notA
        exact (not_lt.mpr (le_of_lt (hmin y (Finset.mem_sdiff.mpr ⟨hyB, hy_notA⟩)))) hy_lt
      exact (mem_toNatSet A y).mpr hyA

private lemma lexFam_iff_isLInitial {n k : ℕ}
    (F : Finset (Finset ℕ)) (G : Finset (Finset (Fin n)))
    (hFsub : Audit.A4123.uniformFam n k F)
    (hGsub : G ⊆ Finset.powersetCard k (Finset.univ : Finset (Fin n)))
    (hcorr : ∀ S : Finset (Fin n), toNatSet S ∈ F ↔ S ∈ G) :
    Audit.A4123.lexFam n k F ↔ Audit.A4123s4.IsLInitial n k G := by
  constructor
  · rintro ⟨_, hlex⟩
    refine ⟨hGsub, fun A hA B hB hlt => ?_⟩
    have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hB_card : B.card = k := (Finset.mem_powersetCard.mp (hGsub hB)).2
    have hBF : toNatSet B ∈ F := (hcorr B).mpr hB
    have hAL : toNatSet A ∈ Audit.A4123.layer (Audit.A4123.initialN n) k :=
      (toNatSet_mem_layer A).mpr hA
    have hbef : Audit.A4123.beforeX (toNatSet A) (toNatSet B) :=
      (beforeX_iff_lexLt hA_card hB_card).mpr hlt
    exact (hcorr A).mp (hlex (toNatSet B) hBF (toNatSet A) hAL hbef)
  · rintro ⟨_, hinit⟩
    refine ⟨hFsub, fun A hAF B hBL hbef => ?_⟩
    have hA_layer := hFsub hAF
    have hA_sub : A ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp hA_layer).1
    have hB_sub : B ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp hBL).1
    have hA_eq : toNatSet (toFinSet n A) = A := toNatSet_toFinSet hA_sub
    have hB_eq : toNatSet (toFinSet n B) = B := toNatSet_toFinSet hB_sub
    have hAG : toFinSet n A ∈ G := (hcorr _).mp (by rwa [hA_eq])
    have hBP : toFinSet n B ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
      (toNatSet_mem_layer _).mp (by rwa [hB_eq])
    have hA_card : (toFinSet n A).card = k := (Finset.mem_powersetCard.mp (hGsub hAG)).2
    have hB_card : (toFinSet n B).card = k := (Finset.mem_powersetCard.mp hBP).2
    have hlt : Audit.A4123s4.lexLt (toFinSet n B) (toFinSet n A) :=
      (beforeX_iff_lexLt hB_card hA_card).mp (by rwa [hA_eq, hB_eq])
    have hBG : toFinSet n B ∈ G := hinit (toFinSet n B) hBP (toFinSet n A) hAG hlt
    have hBF : toNatSet (toFinSet n B) ∈ F := (hcorr _).mpr hBG
    rwa [hB_eq] at hBF

theorem solution : Audit.A4123.claim_4 ↔ Audit.A4123s4.claim_1 := by
  constructor
  · intro h n k l i hk hl hn hi hik
    have hin : i ≤ n := by omega
    have hP_corr : ∀ P : Finset (Fin n),
        toNatSet P ∈ Audit.A4123.coreX n l i ↔ P ∈ Audit.A4123s4.familyP n l i := by
      intro P
      simp only [Audit.A4123.coreX, Audit.A4123s4.familyP, Finset.mem_filter, toNatSet_mem_layer]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hsub x hx
        have hmem : x.val + 1 ∈ Audit.A4123.initialN i := by
          simp only [Audit.A4123.initialN, Finset.mem_Icc]
          omega
        exact (mem_toNatSet P x).mp (hsub hmem)
      · intro hP y hy
        simp only [Audit.A4123.initialN, Finset.mem_Icc] at hy
        have hx : (⟨y - 1, by omega⟩ : Fin n).val + 1 = y := by dsimp only; omega
        rw [← hx, mem_toNatSet]
        exact hP ⟨y - 1, by omega⟩ (by dsimp only; omega)
    obtain ⟨hlexR, hlexP, hcross, hmaxR, hmaxP⟩ := h n k l (by omega) (by omega) hn i hi hik
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A hA
      constructor
      · intro hAR B hBP
        exact (toNatSet_nonempty_inter A B).mp
          (hcross _ ((toNatSet_mem_hitX A).mpr hAR) _ ((hP_corr B).mpr hBP))
      · intro hmeet
        have hsing : Audit.A4123.uniformFam n k {toNatSet A} := by
          intro X hX
          rw [Finset.mem_singleton.mp hX]
          exact (toNatSet_mem_layer A).mpr hA
        have hcr : Audit.A4123.crossX {toNatSet A} (Audit.A4123.coreX n l i) := by
          intro X hX Y hY
          rw [Finset.mem_singleton.mp hX]
          have hY_sub : Y ⊆ Audit.A4123.initialN n :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).1
          have hY_eq : toNatSet (toFinSet n Y) = Y := toNatSet_toFinSet hY_sub
          rw [← hY_eq, toNatSet_nonempty_inter]
          exact hmeet (toFinSet n Y) ((hP_corr _).mp (by rwa [hY_eq]))
        have hsub := hmaxR {toNatSet A} hsing hcr
        exact (toNatSet_mem_hitX A).mp (hsub (Finset.mem_singleton_self _))
    · intro B hB
      constructor
      · intro hBP A hAR
        exact (toNatSet_nonempty_inter A B).mp
          (hcross _ ((toNatSet_mem_hitX A).mpr hAR) _ ((hP_corr B).mpr hBP))
      · intro hmeet
        have hsing : Audit.A4123.uniformFam n l {toNatSet B} := by
          intro Y hY
          rw [Finset.mem_singleton.mp hY]
          exact (toNatSet_mem_layer B).mpr hB
        have hcr : Audit.A4123.crossX (Audit.A4123.hitX n k i) {toNatSet B} := by
          intro X hX Y hY
          rw [Finset.mem_singleton.mp hY]
          have hX_sub : X ⊆ Audit.A4123.initialN n :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).1
          have hX_eq : toNatSet (toFinSet n X) = X := toNatSet_toFinSet hX_sub
          rw [← hX_eq, toNatSet_nonempty_inter]
          exact hmeet (toFinSet n X) ((toNatSet_mem_hitX _).mp (by rwa [hX_eq]))
        have hsub := hmaxP {toNatSet B} hsing hcr
        exact (hP_corr B).mp (hsub (Finset.mem_singleton_self _))
    · exact (lexFam_iff_isLInitial _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        toNatSet_mem_hitX).mp hlexR
    · exact (lexFam_iff_isLInitial _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hP_corr).mp hlexP
  · intro h n k l hk hl hn i hi hik
    have hin : i ≤ n := by omega
    have hP_corr : ∀ P : Finset (Fin n),
        toNatSet P ∈ Audit.A4123.coreX n l i ↔ P ∈ Audit.A4123s4.familyP n l i := by
      intro P
      simp only [Audit.A4123.coreX, Audit.A4123s4.familyP, Finset.mem_filter, toNatSet_mem_layer]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hsub x hx
        have hmem : x.val + 1 ∈ Audit.A4123.initialN i := by
          simp only [Audit.A4123.initialN, Finset.mem_Icc]
          omega
        exact (mem_toNatSet P x).mp (hsub hmem)
      · intro hP y hy
        simp only [Audit.A4123.initialN, Finset.mem_Icc] at hy
        have hx : (⟨y - 1, by omega⟩ : Fin n).val + 1 = y := by dsimp only; omega
        rw [← hx, mem_toNatSet]
        exact hP ⟨y - 1, by omega⟩ (by dsimp only; omega)
    obtain ⟨hRiff, hPiff, hinitR, hinitP⟩ := h n k l i (by omega) (by omega) hn hi hik
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (lexFam_iff_isLInitial _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        toNatSet_mem_hitX).mpr hinitR
    · exact (lexFam_iff_isLInitial _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hP_corr).mpr hinitP
    · intro X hX Y hY
      have hX_sub : X ⊆ Audit.A4123.initialN n :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).1
      have hY_sub : Y ⊆ Audit.A4123.initialN n :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).1
      have hX_eq : toNatSet (toFinSet n X) = X := toNatSet_toFinSet hX_sub
      have hY_eq : toNatSet (toFinSet n Y) = Y := toNatSet_toFinSet hY_sub
      rw [← hX_eq, ← hY_eq, toNatSet_nonempty_inter]
      have hXR : toFinSet n X ∈ Audit.A4123s4.familyR n k i :=
        (toNatSet_mem_hitX _).mp (by rwa [hX_eq])
      have hYP : toFinSet n Y ∈ Audit.A4123s4.familyP n l i :=
        (hP_corr _).mp (by rwa [hY_eq])
      exact (hRiff (toFinSet n X) ((Finset.mem_filter.mp hXR).1)).mp hXR (toFinSet n Y) hYP
    · intro A hA hcr X hXA
      have hX_layer := hA hXA
      have hX_sub : X ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp hX_layer).1
      have hX_eq : toNatSet (toFinSet n X) = X := toNatSet_toFinSet hX_sub
      have hXP : toFinSet n X ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
        (toNatSet_mem_layer _).mp (by rwa [hX_eq])
      have hXR : toFinSet n X ∈ Audit.A4123s4.familyR n k i := by
        rw [hRiff _ hXP]
        intro B hBP
        rw [← toNatSet_nonempty_inter, hX_eq]
        exact hcr X hXA (toNatSet B) ((hP_corr B).mpr hBP)
      have hmem : toNatSet (toFinSet n X) ∈ Audit.A4123.hitX n k i :=
        (toNatSet_mem_hitX _).mpr hXR
      rwa [hX_eq] at hmem
    · intro B hB hcr Y hYB
      have hY_layer := hB hYB
      have hY_sub : Y ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp hY_layer).1
      have hY_eq : toNatSet (toFinSet n Y) = Y := toNatSet_toFinSet hY_sub
      have hYP : toFinSet n Y ∈ Finset.powersetCard l (Finset.univ : Finset (Fin n)) :=
        (toNatSet_mem_layer _).mp (by rwa [hY_eq])
      have hYcore : toFinSet n Y ∈ Audit.A4123s4.familyP n l i := by
        rw [hPiff _ hYP]
        intro A hAR
        rw [← toNatSet_nonempty_inter, hY_eq]
        exact hcr (toNatSet A) ((toNatSet_mem_hitX A).mpr hAR) Y hYB
      have hmem : toNatSet (toFinSet n Y) ∈ Audit.A4123.coreX n l i :=
        (hP_corr _).mpr hYcore
      rwa [hY_eq] at hmem

end Sub.S6336
