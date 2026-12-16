import Mathlib
import Audit.A4068
import Audit.A4068s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4488

theorem solution : Audit.A4068.claim_4 ↔ Audit.A4068s4.claim_1 := by
  classical
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s4.ksets n k := by
    intro n k F; rfl
  have hC : ∀ F G, Audit.A4068.crossX F G ↔ Audit.A4068s4.isCross F G := by
    intro F G
    unfold Audit.A4068.crossX Audit.A4068s4.isCross
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  have hBef : ∀ A B : Finset ℕ, A.card = B.card →
      (Audit.A4068.beforeX A B ↔ Audit.A4068s4.lexLess A B) := by
    intro A B hcard
    constructor
    · rintro ⟨x, hxA, hxB, hag⟩
      have hxA' : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
      have hmin : ∀ a' ∈ A \ B, x ≤ a' := by
        intro a' ha'
        rw [Finset.mem_sdiff] at ha'
        by_contra hlt
        have hlt' : a' < x := by omega
        have he := hag a' hlt'
        rw [he] at ha'
        exact ha'.2 ha'.1
      have hgt : ∀ b ∈ B \ A, x < b := by
        intro b hb
        rw [Finset.mem_sdiff] at hb
        have hxb : b ≠ x := fun h => hxB (h ▸ hb.1)
        have hbx : ¬ b < x := by
          intro hlt
          have he := hag b hlt
          rw [he] at hb
          exact hb.2 hb.1
        omega
      have hBA : (B \ A).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hsub : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hne
        have hEq : B = A := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hxB (hEq ▸ hxA)
      exact ⟨hBA, x, hxA', hmin, hgt⟩
    · rintro ⟨hBA, x, hxA', hmin, hgt⟩
      rw [Finset.mem_sdiff] at hxA'
      refine ⟨x, hxA'.1, hxA'.2, ?_⟩
      intro i hi
      constructor
      · intro hiA
        by_contra hiB
        have : i ∈ A \ B := Finset.mem_sdiff.mpr ⟨hiA, hiB⟩
        have := hmin i this
        omega
      · intro hiB
        by_contra hiA
        have : i ∈ B \ A := Finset.mem_sdiff.mpr ⟨hiB, hiA⟩
        have := hgt i this
        omega
  have hAsymm : ∀ A B : Finset ℕ,
      Audit.A4068s4.lexLess A B → ¬ Audit.A4068s4.lexLess B A := by
    rintro A B ⟨_, a, ha, _, hgt⟩ ⟨_, b, hb, _, hgt'⟩
    have hab : a < b := hgt b hb
    have hba : b < a := hgt' a ha
    omega
  have hIrrefl : ∀ A : Finset ℕ, ¬ Audit.A4068s4.lexLess A A := by
    intro A h
    obtain ⟨x, hx⟩ := h.1
    simp at hx
  have hBefTrans : ∀ X Y Z : Finset ℕ,
      Audit.A4068.beforeX X Y → Audit.A4068.beforeX Y Z → Audit.A4068.beforeX X Z := by
    rintro X Y Z ⟨a, haX, haY, hagXY⟩ ⟨b, hbY, hbZ, hagYZ⟩
    have ha_gt : ∀ y ∈ Y \ X, a < y := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      have hay : y ≠ a := fun h => haY (h ▸ hy.1)
      have hya : ¬ y < a := by
        intro hlt
        have he := hagXY y hlt
        rw [he] at hy
        exact hy.2 hy.1
      omega
    by_cases hab : a < b
    · refine ⟨a, haX, ?_, ?_⟩
      · intro haZ
        have := (hagYZ a hab).mpr haZ
        exact haY this
      · intro i hi
        exact (hagXY i hi).trans (hagYZ i (by omega))
    · have hba : b < a := by
        have hne : a ≠ b := by
          intro h
          apply haY
          rw [h]
          exact hbY
        omega
      have hbX : b ∈ X := by
        by_contra hbX
        have hbYX : b ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hbY, hbX⟩
        have := ha_gt b hbYX
        omega
      refine ⟨b, hbX, hbZ, ?_⟩
      intro i hi
      exact (hagXY i (by omega)).trans (hagYZ i hi)
  have hTrans : ∀ X Y Z : Finset ℕ, X.card = Y.card → Y.card = Z.card →
      Audit.A4068s4.lexLess X Y → Audit.A4068s4.lexLess Y Z →
      Audit.A4068s4.lexLess X Z := by
    intro X Y Z hXY hYZ h1 h2
    have hb1 : Audit.A4068.beforeX X Y := (hBef X Y hXY).mpr h1
    have hb2 : Audit.A4068.beforeX Y Z := (hBef Y Z hYZ).mpr h2
    exact (hBef X Z (by omega)).mp (hBefTrans X Y Z hb1 hb2)
  have hTotal : ∀ A B : Finset ℕ, A.card = B.card → A ≠ B →
      Audit.A4068s4.lexLess A B ∨ Audit.A4068s4.lexLess B A := by
    intro A B hcard hne
    have hAB : (A \ B).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp h
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hBA : (B \ A).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hsub : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp h
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let a := (A \ B).min' hAB
    let b := (B \ A).min' hBA
    have ha : a ∈ A \ B := Finset.min'_mem _ _
    have hb : b ∈ B \ A := Finset.min'_mem _ _
    have hane : ∀ x ∈ A \ B, a ≤ x := fun x hx => Finset.min'_le _ _ hx
    have hbne : ∀ y ∈ B \ A, b ≤ y := fun y hy => Finset.min'_le _ _ hy
    have hnab : a ≠ b := by
      intro hab
      rw [Finset.mem_sdiff] at ha hb
      exact ha.2 (hab ▸ hb.1)
    rcases lt_or_gt_of_ne hnab with hlt | hgt
    · left
      refine ⟨hBA, a, ha, hane, ?_⟩
      intro y hy
      have := hbne y hy
      omega
    · right
      refine ⟨hAB, b, hb, hbne, ?_⟩
      intro x hx
      have := hane x hx
      omega
  have hPredMono : ∀ (n k : ℕ) (A B : Finset ℕ),
      A ∈ Audit.A4068s4.ksets n k → B ∈ Audit.A4068s4.ksets n k →
      Audit.A4068s4.lexLess B A →
      ((Audit.A4068s4.ksets n k).filter (fun C => Audit.A4068s4.lexLess C B)) ⊂
        ((Audit.A4068s4.ksets n k).filter (fun C => Audit.A4068s4.lexLess C A)) := by
    intro n k A B hA hB hBA
    have hcardU : ∀ X ∈ Audit.A4068s4.ksets n k, X.card = k := fun X hX =>
      (Finset.mem_powersetCard.mp hX).2
    have hsub : ((Audit.A4068s4.ksets n k).filter (fun C => Audit.A4068s4.lexLess C B)) ⊆
        ((Audit.A4068s4.ksets n k).filter (fun C => Audit.A4068s4.lexLess C A)) := by
      intro C hC
      rw [Finset.mem_filter] at hC
      rw [Finset.mem_filter]
      refine ⟨hC.1, ?_⟩
      exact hTrans C B A (by rw [hcardU C hC.1, hcardU B hB])
        (by rw [hcardU B hB, hcardU A hA]) hC.2 hBA
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro hEq
    have hmem : B ∈ (Audit.A4068s4.ksets n k).filter (fun C => Audit.A4068s4.lexLess C A) :=
      Finset.mem_filter.mpr ⟨hB, hBA⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hIrrefl B hmem.2
  have hRankCard : ∀ (n k : ℕ) (m : ℕ), m ≤ (Audit.A4068s4.ksets n k).card →
      (Audit.A4068s4.lexSeg n k m).card = m := by
    intro n k m hm
    let U := Audit.A4068s4.ksets n k
    let r : Finset ℕ → ℕ := fun A => (U.filter (fun C => Audit.A4068s4.lexLess C A)).card
    have hcardU : ∀ X ∈ U, X.card = k := fun X hX =>
      (Finset.mem_powersetCard.mp hX).2
    have hrInj : ∀ A ∈ U, ∀ B ∈ U, r A = r B → A = B := by
      intro A hA B hB heq
      by_contra hne
      rcases hTotal A B (by rw [hcardU A hA, hcardU B hB]) hne with hAB | hBA
      · have hlt := Finset.card_lt_card (hPredMono n k B A hB hA hAB)
        dsimp only [r] at heq
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
      · have hlt := Finset.card_lt_card (hPredMono n k A B hA hB hBA)
        dsimp only [r] at heq
        rw [← heq] at hlt
        exact absurd hlt (lt_irrefl _)
    have hrLt : ∀ A ∈ U, r A < U.card := by
      intro A hA
      have hsub : U.filter (fun C => Audit.A4068s4.lexLess C A) ⊆ U.erase A := by
        intro C hC
        rw [Finset.mem_filter] at hC
        rw [Finset.mem_erase]
        refine ⟨?_, hC.1⟩
        intro hCA
        rw [hCA] at hC
        exact hIrrefl A hC.2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hA] at h1
      simp only [r]
      have hpos : 0 < U.card := Finset.card_pos.mpr ⟨A, hA⟩
      omega
    have hImg : U.image r = Finset.range U.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨A, hA, rfl⟩ := hx
        rw [Finset.mem_range]
        exact hrLt A hA
      · have hinjOn : Set.InjOn r ↑U := by
          intro A hA B hB heq
          exact hrInj A (Finset.mem_coe.mp hA) B (Finset.mem_coe.mp hB) heq
        rw [Finset.card_image_of_injOn hinjOn]
        simp
    have hFilterCard : (U.filter (fun A => r A < m)).card = m := by
      have hinjOn : Set.InjOn r ↑(U.filter (fun A => r A < m)) := by
        intro A hA B hB heq
        have hA' := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1
        have hB' := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).1
        exact hrInj A hA' B hB' heq
      have himg : (U.filter (fun A => r A < m)).image r =
          (Finset.range U.card).filter (fun i => i < m) := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_image] at hx
          obtain ⟨A, hA, rfl⟩ := hx
          rw [Finset.mem_filter] at hA
          rw [Finset.mem_filter]
          exact ⟨by rw [← hImg]; exact Finset.mem_image.mpr ⟨A, hA.1, rfl⟩, hA.2⟩
        · intro hx
          rw [Finset.mem_filter] at hx
          have hx' : x ∈ U.image r := by rw [hImg]; exact hx.1
          rw [Finset.mem_image] at hx'
          obtain ⟨A, hA, rfl⟩ := hx'
          rw [Finset.mem_image]
          refine ⟨A, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨hA, hx.2⟩
      have hrange : (Finset.range U.card).filter (fun i => i < m) = Finset.range m := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨lt_of_lt_of_le h hm, h⟩
      have := Finset.card_image_of_injOn hinjOn
      rw [himg, hrange, Finset.card_range] at this
      exact this.symm
    have hseg : Audit.A4068s4.lexSeg n k m = U.filter (fun A => r A < m) := by
      simp only [Audit.A4068s4.lexSeg, U, r]
    rw [hseg]
    exact hFilterCard
  have hSegDown : ∀ (n k m : ℕ) (A B : Finset ℕ),
      A ∈ Audit.A4068s4.lexSeg n k m → B ∈ Audit.A4068s4.ksets n k →
      Audit.A4068s4.lexLess B A → B ∈ Audit.A4068s4.lexSeg n k m := by
    intro n k m A B hA hB hBA
    have hcardU : ∀ X ∈ Audit.A4068s4.ksets n k, X.card = k := fun X hX =>
      (Finset.mem_powersetCard.mp hX).2
    have hAh := Finset.mem_filter.mp hA
    have hsub := hPredMono n k A B (hAh.1) hB hBA
    have hlt : ((Audit.A4068s4.ksets n k).filter
        (fun C => Audit.A4068s4.lexLess C B)).card <
        ((Audit.A4068s4.ksets n k).filter
        (fun C => Audit.A4068s4.lexLess C A)).card := Finset.card_lt_card hsub
    rw [Audit.A4068s4.lexSeg] at hA ⊢
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hB, by omega⟩
  have hLexFamBridge : ∀ n k F,
      Audit.A4068.lexFam n k F ↔
        F ⊆ Audit.A4068s4.ksets n k ∧
          ∀ A ∈ F, ∀ B ∈ Audit.A4068s4.ksets n k,
            Audit.A4068s4.lexLess B A → B ∈ F := by
    intro n k F
    unfold Audit.A4068.lexFam
    constructor
    · rintro ⟨hu, hd⟩
      refine ⟨(hU n k F).mp hu, ?_⟩
      intro A hA B hB hBA
      have hA' : A ∈ Audit.A4068s4.ksets n k := (hU n k F).mp hu hA
      have hcard : A.card = B.card := by
        rw [(Finset.mem_powersetCard.mp hA').2, (Finset.mem_powersetCard.mp hB).2]
      have hbef : Audit.A4068.beforeX B A := by
        have hBA' : Audit.A4068s4.lexLess B A := hBA
        exact (hBef B A hcard.symm).mpr hBA'
      have hBl : B ∈ Audit.A4068.layer (Audit.A4068.initialN n) k := hB
      exact hd A hA B hBl hbef
    · rintro ⟨hsub, hd⟩
      refine ⟨(hU n k F).mpr hsub, ?_⟩
      intro A hA B hB hBA
      have hA' : A ∈ Audit.A4068s4.ksets n k := hsub hA
      have hB' : B ∈ Audit.A4068s4.ksets n k := hB
      have hcard : B.card = A.card := by
        rw [(Finset.mem_powersetCard.mp hA').2, (Finset.mem_powersetCard.mp hB').2]
      exact hd A hA B hB' ((hBef B A hcard).mp hBA)
  have hLexSegIsFam : ∀ (n k m : ℕ), m ≤ (Audit.A4068s4.ksets n k).card →
      Audit.A4068.lexFam n k (Audit.A4068s4.lexSeg n k m) := by
    intro n k m hm
    rw [hLexFamBridge]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro A hA B hB hBA
    exact hSegDown n k m A B hA hB hBA
  have hLexFamEq : ∀ (n k : ℕ) (F : Finset (Finset ℕ)),
      F ⊆ Audit.A4068s4.ksets n k →
      (∀ A ∈ F, ∀ B ∈ Audit.A4068s4.ksets n k, Audit.A4068s4.lexLess B A → B ∈ F) →
      F = Audit.A4068s4.lexSeg n k F.card := by
    intro n k F hsub hdown
    ext A
    constructor
    · intro hAF
      have hAU : A ∈ Audit.A4068s4.ksets n k := hsub hAF
      rw [Audit.A4068s4.lexSeg, Finset.mem_filter]
      refine ⟨hAU, ?_⟩
      have hsubPred : (Audit.A4068s4.ksets n k).filter
          (fun C => Audit.A4068s4.lexLess C A) ⊆ F.erase A := by
        intro C hC
        rw [Finset.mem_filter] at hC
        rw [Finset.mem_erase]
        refine ⟨?_, hdown A hAF C hC.1 hC.2⟩
        intro hCA
        rw [hCA] at hC
        exact hIrrefl A hC.2
      have h1 := Finset.card_le_card hsubPred
      rw [Finset.card_erase_of_mem hAF] at h1
      have hpos : 0 < F.card := Finset.card_pos.mpr ⟨A, hAF⟩
      omega
    · intro hAseg
      by_contra hAF
      rw [Audit.A4068s4.lexSeg, Finset.mem_filter] at hAseg
      obtain ⟨hAU, hrank⟩ := hAseg
      have hsl : F ⊆ (Audit.A4068s4.ksets n k).filter
          (fun C => Audit.A4068s4.lexLess C A) := by
        intro B hBF
        rw [Finset.mem_filter]
        refine ⟨hsub hBF, ?_⟩
        have hcard : B.card = A.card := by
          rw [(Finset.mem_powersetCard.mp (hsub hBF)).2,
            (Finset.mem_powersetCard.mp hAU).2]
        have hne : B ≠ A := fun h => hAF (h ▸ hBF)
        rcases hTotal B A hcard hne with hlt | hgt
        · exact hlt
        · exact absurd (hdown B hBF A hAU hgt) hAF
      have hle := Finset.card_le_card hsl
      omega
  have hLayer : ∀ (n k : ℕ) (X : Finset ℕ),
      X ∈ Audit.A4068.layer (Audit.A4068.initialN n) k ↔
        X ∈ Audit.A4068s4.ksets n k := by
    intro n k X
    constructor
    · intro h
      rw [Audit.A4068.layer, Finset.mem_powersetCard] at h
      rw [Audit.A4068s4.ksets, Finset.mem_powersetCard]
      exact ⟨h.1, h.2⟩
    · intro h
      rw [Audit.A4068s4.ksets, Finset.mem_powersetCard] at h
      rw [Audit.A4068.layer, Finset.mem_powersetCard]
      exact ⟨h.1, h.2⟩
  unfold Audit.A4068.claim_4 Audit.A4068s4.claim_1
  constructor
  · intro H n a b hna han hnb hbn A B hA hB hCross
    have hmA : A.card ≤ (Audit.A4068s4.ksets n a).card := Finset.card_le_card hA
    have hmB : B.card ≤ (Audit.A4068s4.ksets n b).card := Finset.card_le_card hB
    have h0 := H n a b A B ((hU n a A).mpr hA) ((hU n b B).mpr hB)
      ((hC A B).mpr hCross)
      (Audit.A4068s4.lexSeg n a A.card) (Audit.A4068s4.lexSeg n b B.card)
      (hLexSegIsFam n a A.card hmA) (hLexSegIsFam n b B.card hmB)
      (hRankCard n a A.card hmA) (hRankCard n b B.card hmB)
    exact (hC _ _).mp h0
  · intro H n a b F G hF hG hCross F' G' hLF hLG hcardF hcardG
    unfold Audit.A4068.uniformFam at hF hG
    rw [hC] at hCross ⊢
    unfold Audit.A4068s4.isCross at hCross
    have hFsub : F ⊆ Audit.A4068s4.ksets n a := by
      intro X hX
      exact (hLayer n a X).mp (hF hX)
    have hGsub : G ⊆ Audit.A4068s4.ksets n b := by
      intro X hX
      exact (hLayer n b X).mp (hG hX)
    obtain ⟨hF'le, hF'down⟩ := (hLexFamBridge n a F').mp hLF
    obtain ⟨hG'le, hG'down⟩ := (hLexFamBridge n b G').mp hLG
    intro A hA B hB
    have hAU : A ∈ Audit.A4068s4.ksets n a := hF'le hA
    have hBU : B ∈ Audit.A4068s4.ksets n b := hG'le hB
    have hAsub : A ⊆ Audit.A4068s4.ground n := (Finset.mem_powersetCard.mp hAU).1
    have hAcard : A.card = a := (Finset.mem_powersetCard.mp hAU).2
    have hBcard : B.card = b := (Finset.mem_powersetCard.mp hBU).2
    have hAle : a ≤ n := by
      have h1 := Finset.card_le_card hAsub
      have hg : (Audit.A4068s4.ground n).card = n := by
        unfold Audit.A4068s4.ground
        simp
      rw [hAcard, hg] at h1
      exact h1
    have hApos : 0 < a := by
      have hFpos : 0 < F.card := by
        have h1 : 0 < F'.card := Finset.card_pos.mpr ⟨A, hA⟩
        omega
      have hGpos : 0 < G.card := by
        have h1 : 0 < G'.card := Finset.card_pos.mpr ⟨B, hB⟩
        omega
      obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hFpos
      obtain ⟨B0, hB0⟩ := Finset.card_pos.mp hGpos
      obtain ⟨x, hx⟩ := hCross A0 hA0 B0 hB0
      have hx0 := (Finset.mem_inter.mp hx).1
      have hA0card : A0.card = a := (Finset.mem_powersetCard.mp (hFsub hA0)).2
      have hpos : 0 < A0.card := Finset.card_pos.mpr ⟨x, hx0⟩
      omega
    by_cases haN : a = n
    · have hAeq : A = Audit.A4068s4.ground n := by
        apply Finset.eq_of_subset_of_card_le hAsub
        have hg : (Audit.A4068s4.ground n).card = n := by
          unfold Audit.A4068s4.ground
          simp
        rw [hAcard, haN, hg]
      have hBne : B.Nonempty := by
        rw [← Finset.card_pos]
        have hbpos : 0 < b := by
          have hBsub := (Finset.mem_powersetCard.mp hBU).1
          have h1 := Finset.card_le_card hBsub
          have hg : (Audit.A4068s4.ground n).card = n := by
            unfold Audit.A4068s4.ground
            simp
          rw [hBcard, hg] at h1
          -- need b > 0 from A0∩B0
          have hFpos : 0 < F.card := by
            have h1 : 0 < F'.card := Finset.card_pos.mpr ⟨A, hA⟩
            omega
          have hGpos : 0 < G.card := by
            have h1 : 0 < G'.card := Finset.card_pos.mpr ⟨B, hB⟩
            omega
          obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hFpos
          obtain ⟨B0, hB0⟩ := Finset.card_pos.mp hGpos
          obtain ⟨x, hx⟩ := hCross A0 hA0 B0 hB0
          have hx0 := (Finset.mem_inter.mp hx).2
          have hB0card : B0.card = b := (Finset.mem_powersetCard.mp (hGsub hB0)).2
          have hpos : 0 < B0.card := Finset.card_pos.mpr ⟨x, hx0⟩
          omega
        rw [hBcard]; exact hbpos
      obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, Finset.mem_inter.mpr ⟨?_, hxB⟩⟩
      rw [hAeq]
      exact (Finset.mem_powersetCard.mp hBU).1 hxB
    · have hale : a < n := by omega
      by_cases hbN : b = n
      · have hBeq : B = Audit.A4068s4.ground n := by
          apply Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp hBU).1
          have hg : (Audit.A4068s4.ground n).card = n := by
            unfold Audit.A4068s4.ground
            simp
          rw [hBcard, hbN, hg]
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hxA⟩ := hAne
        refine ⟨x, Finset.mem_inter.mpr ⟨hxA, ?_⟩⟩
        rw [hBeq]
        exact hAsub hxA
      · have hble : b < n := by
          have hBsub := (Finset.mem_powersetCard.mp hBU).1
          have h1 := Finset.card_le_card hBsub
          have hg : (Audit.A4068s4.ground n).card = n := by
            unfold Audit.A4068s4.ground
            simp
          rw [hBcard, hg] at h1
          omega
        have hbpos : 0 < b := by
          have hFpos : 0 < F.card := by
            have h1 : 0 < F'.card := Finset.card_pos.mpr ⟨A, hA⟩
            omega
          have hGpos : 0 < G.card := by
            have h1 : 0 < G'.card := Finset.card_pos.mpr ⟨B, hB⟩
            omega
          obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hFpos
          obtain ⟨B0, hB0⟩ := Finset.card_pos.mp hGpos
          obtain ⟨x, hx⟩ := hCross A0 hA0 B0 hB0
          have hx0 := (Finset.mem_inter.mp hx).2
          have hB0card : B0.card = b := (Finset.mem_powersetCard.mp (hGsub hB0)).2
          have hpos : 0 < B0.card := Finset.card_pos.mpr ⟨x, hx0⟩
          omega
        have h0 := H n a b hApos hale hbpos hble F G hFsub hGsub hCross
        have hFeq : F' = Audit.A4068s4.lexSeg n a F.card := by
          have := hLexFamEq n a F' hF'le hF'down
          rw [hcardF] at this
          exact this
        have hGeq : G' = Audit.A4068s4.lexSeg n b G.card := by
          have := hLexFamEq n b G' hG'le hG'down
          rw [hcardG] at this
          exact this
        have h0' := h0
        rw [← hFeq, ← hGeq] at h0'
        exact h0' A hA B hB

end Sub.S4488
