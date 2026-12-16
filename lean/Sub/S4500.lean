import Mathlib
import Audit.A4068
import Audit.A4068s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4500

theorem solution : Audit.A4068.claim_3 ↔ Audit.A4068s3.claim_1 := by
  classical
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s3.ksets n k := by
    intro n k F; rfl
  have hM : ∀ F, Audit.A4068.meetsFam F ↔ Audit.A4068s3.isInter F := by
    intro F
    unfold Audit.A4068.meetsFam Audit.A4068s3.isInter
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  have hLayer : ∀ (n k : ℕ) (X : Finset ℕ),
      X ∈ Audit.A4068.layer (Audit.A4068.initialN n) k ↔
        X ∈ Audit.A4068s3.ksets n k := by
    intro n k X
    constructor
    · intro h
      rw [Audit.A4068.layer, Finset.mem_powersetCard] at h
      rw [Audit.A4068s3.ksets, Finset.mem_powersetCard]
      exact ⟨h.1, h.2⟩
    · intro h
      rw [Audit.A4068s3.ksets, Finset.mem_powersetCard] at h
      rw [Audit.A4068.layer, Finset.mem_powersetCard]
      exact ⟨h.1, h.2⟩
  have hShiftSet : ∀ i j (A : Finset ℕ), Audit.A4068s3.shiftSet i j A =
      UV.compress ({i} : Finset ℕ) {j} A := by
    intro i j A
    unfold Audit.A4068s3.shiftSet UV.compress
    by_cases h : j ∈ A ∧ i ∉ A
    · rw [if_pos h]
      have hd : Disjoint ({i} : Finset ℕ) A := by
        rw [Finset.disjoint_singleton_left]
        exact h.2
      have hle : ({j} : Finset ℕ) ≤ A := by
        rw [Finset.singleton_subset_iff]
        exact h.1
      rw [if_pos ⟨hd, hle⟩]
      have hne : i ≠ j := fun hij => h.2 (hij ▸ h.1)
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (hxi | ⟨hxj, hxA⟩)
        · subst hxi
          exact ⟨Or.inr rfl, hne⟩
        · exact ⟨Or.inl hxA, hxj⟩
      · rintro ⟨hxA | hxi, hxj⟩
        · exact Or.inr ⟨hxj, hxA⟩
        · subst hxi
          exact Or.inl rfl
    · rw [if_neg h]
      have hc : ¬ (Disjoint ({i} : Finset ℕ) A ∧ ({j} : Finset ℕ) ≤ A) := by
        rintro ⟨hd, hle⟩
        rw [Finset.disjoint_singleton_left] at hd
        rw [Finset.singleton_subset_iff] at hle
        exact h ⟨hle, hd⟩
      rw [if_neg hc]
  have hMem : ∀ (i j : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ),
      A ∈ Audit.A4068s3.shiftFam i j F ↔ A ∈ UV.compression ({i} : Finset ℕ) {j} F := by
    intro i j F A
    rw [UV.mem_compression]
    unfold Audit.A4068s3.shiftFam
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨B, hB, hBA⟩ | ⟨hA, hcA⟩)
      · by_cases hAF : A ∈ F
        · left
          refine ⟨hAF, ?_⟩
          have hSS : Audit.A4068s3.shiftSet i j (Audit.A4068s3.shiftSet i j B) =
              Audit.A4068s3.shiftSet i j B := by
            rw [hShiftSet i j (Audit.A4068s3.shiftSet i j B), hShiftSet i j B, UV.compress_idem]
          have hcomp : UV.compress ({i} : Finset ℕ) {j} A = A := by
            rw [← hBA, ← hShiftSet i j (Audit.A4068s3.shiftSet i j B)]
            exact hSS
          rw [hcomp]
          exact hAF
        · right
          refine ⟨hAF, B, hB, ?_⟩
          rw [← hShiftSet i j B]
          exact hBA
      · left
        refine ⟨hA, ?_⟩
        rw [← hShiftSet i j A]
        exact hcA
    · rintro (⟨hA, hcA⟩ | ⟨hAF, B, hB, hBA⟩)
      · right
        exact ⟨hA, (hShiftSet i j A).symm ▸ hcA⟩
      · left
        refine ⟨B, hB, ?_⟩
        rw [hShiftSet i j B]
        exact hBA
  have hMove : ∀ i j F, Audit.A4068s3.shiftFam i j F = Audit.A4068.moveF j i F := by
    intro i j F
    unfold Audit.A4068.moveF
    apply Finset.ext
    intro A
    rw [hMem]
  have hSh : ∀ n F, Audit.A4068.shiftedF n F ↔ Audit.A4068s3.isShifted n F := by
    intro n F
    unfold Audit.A4068.shiftedF Audit.A4068.shiftedFrom Audit.A4068s3.isShifted
    constructor
    · intro h i j h1 hij hjn
      rw [hMove]
      exact h h1 hij hjn
    · intro h i j h1 hji hin
      rw [← hMove j i]
      exact h j i h1 hji hin
  have hBef : ∀ A B : Finset ℕ, A.card = B.card →
      (Audit.A4068.beforeX A B ↔ Audit.A4068s3.lexLess A B) := by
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
      Audit.A4068s3.lexLess A B → ¬ Audit.A4068s3.lexLess B A := by
    rintro A B ⟨_, a, ha, _, hgt⟩ ⟨_, b, hb, _, hgt'⟩
    have hab : a < b := hgt b hb
    have hba : b < a := hgt' a ha
    omega
  have hIrrefl : ∀ A : Finset ℕ, ¬ Audit.A4068s3.lexLess A A := by
    intro A h
    obtain ⟨x, hx⟩ := h.1
    simp at hx
  have hTotal : ∀ A B : Finset ℕ, A.card = B.card → A ≠ B →
      Audit.A4068s3.lexLess A B ∨ Audit.A4068s3.lexLess B A := by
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
  have hFinal : ∀ (n k : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ),
      F ⊆ Audit.A4068s3.ksets n k →
      (Audit.A4068.finalX F A ↔ A ∈ F ∧ ∀ B ∈ F, ¬ Audit.A4068s3.lexLess A B) := by
    intro n k F A hFsub
    unfold Audit.A4068.finalX
    constructor
    · rintro ⟨hAF, hbef⟩
      refine ⟨hAF, ?_⟩
      intro B hBF hAB
      have hcard : A.card = B.card := by
        rw [(Finset.mem_powersetCard.mp (hFsub hAF)).2,
          (Finset.mem_powersetCard.mp (hFsub hBF)).2]
      have hne : B ≠ A := by
        intro h
        exact hIrrefl A (h ▸ hAB)
      have hBA : Audit.A4068.beforeX B A := hbef B hBF hne
      have hBA' : Audit.A4068s3.lexLess B A :=
        (hBef B A hcard.symm).mp hBA
      exact hAsymm A B hAB hBA'
    · rintro ⟨hAF, hmax⟩
      refine ⟨hAF, ?_⟩
      intro B hBF hBAne
      have hcard : A.card = B.card := by
        rw [(Finset.mem_powersetCard.mp (hFsub hAF)).2,
          (Finset.mem_powersetCard.mp (hFsub hBF)).2]
      have hnot : ¬ Audit.A4068s3.lexLess A B := hmax B hBF
      rcases hTotal A B hcard (Ne.symm hBAne) with hAB | hBA
      · exact absurd hAB hnot
      · exact (hBef B A hcard.symm).mpr hBA
  have hPeak : ∀ (A : Finset ℕ) (l : ℕ),
      Audit.A4068.lastPeakX A l ↔
        1 ≤ l ∧ (A ∩ Audit.A4068s3.ground (2 * l - 1)).card = l ∧
          ∀ l', 1 ≤ l' → (A ∩ Audit.A4068s3.ground (2 * l' - 1)).card = l' → l' ≤ l := by
    intro A l
    unfold Audit.A4068.lastPeakX Audit.A4068.countAt
    constructor
    · rintro ⟨h1, hc, hmax⟩
      refine ⟨h1, hc, ?_⟩
      intro l' h1' hc'
      by_contra hlt
      have hlt' : l < l' := by omega
      exact hmax l' hlt' hc'
    · rintro ⟨h1, hc, hmax⟩
      refine ⟨h1, hc, ?_⟩
      intro m hm heq
      have h1m : 1 ≤ m := by omega
      have := hmax m h1m heq
      omega
  have hTrA : ∀ (n k : ℕ) (A : Finset ℕ) (l : ℕ),
      Audit.A4068.traceX (Audit.A4068.initialN n) k (Audit.A4068.initialN (2*l))
          (A ∩ Audit.A4068.initialN (2*l)) = Audit.A4068s3.subAFam n k A l := by
    intro n k A l
    unfold Audit.A4068.traceX Audit.A4068s3.subAFam
    rfl
  have hTrB : ∀ (n k : ℕ) (A : Finset ℕ) (l : ℕ),
      Audit.A4068.traceX (Audit.A4068.initialN n) k (Audit.A4068.initialN (2*l))
          (Audit.A4068.initialN (2*l) \ A) = Audit.A4068s3.subBFam n k A l := by
    intro n k A l
    unfold Audit.A4068.traceX Audit.A4068s3.subBFam
    rfl
  have hSw : ∀ (n k : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) (l : ℕ),
      Audit.A4068.switchX n k F A l =
        (F \ Audit.A4068s3.subAFam n k A l) ∪ Audit.A4068s3.subBFam n k A l := by
    intro n k F A l
    unfold Audit.A4068.switchX
    dsimp only
    rw [hTrA n k A l, hTrB n k A l]
  unfold Audit.A4068.claim_3 Audit.A4068s3.claim_1
  constructor
  · intro H n k hk hn F hF hI hS hno F0 hF0 hmax l hl hcard hmaxl
    dsimp only
    have hu : Audit.A4068.uniformFam n k F := (hU n k F).mpr hF
    have hm : Audit.A4068.meetsFam F := (hM F).mpr hI
    have hno' : ¬ Audit.A4068.hasCenter n F := by
      rintro ⟨x, hx, hall⟩
      exact hno ⟨x, hall⟩
    have hs : Audit.A4068.shiftedF n F := (hSh n F).mpr hS
    have hfin : Audit.A4068.finalX F F0 :=
      (hFinal n k F F0 hF).mpr ⟨hF0, hmax⟩
    obtain ⟨hex, hforall⟩ := H n k hk hn F hu hm hno' hs F0 hfin
    have hlast : Audit.A4068.lastPeakX F0 l :=
      (hPeak F0 l).mpr ⟨hl, hcard, hmaxl⟩
    obtain ⟨hu', hm', hbef, hcardle⟩ := hforall l hlast
    refine ⟨?_, ?_, ?_⟩
    · rw [← hSw n k F F0 l]
      exact (hM _).mp hm'
    · intro B hB
      rw [← hSw n k F F0 l] at hB
      have hBU : B ∈ Audit.A4068s3.ksets n k :=
        (hLayer n k B).mp (hu' hB)
      have hF0card : F0.card = k := (Finset.mem_powersetCard.mp (hF hF0)).2
      have hBcard : B.card = k := (Finset.mem_powersetCard.mp hBU).2
      exact (hBef B F0 (by rw [hBcard, hF0card])).mp (hbef B hB)
    · rw [hSw n k F F0 l] at hcardle
      exact hcardle
  · intro H n k hk hn F hF hI hC hS A hfin
    have hFsub : F ⊆ Audit.A4068s3.ksets n k := (hU n k F).mp hF
    obtain ⟨hAF, hmax⟩ := (hFinal n k F A hFsub).mp hfin
    have hI' : Audit.A4068s3.isInter F := (hM F).mp hI
    have hS' : Audit.A4068s3.isShifted n F := (hSh n F).mp hS
    have hno : ¬ ∃ x : ℕ, ∀ B ∈ F, x ∈ B := by
      rintro ⟨x, hx⟩
      apply hC
      refine ⟨x, ?_, hx⟩
      exact (Audit.A4068.in_layer.mp (hF hAF)).1 (hx A hAF)
    refine ⟨?_, ?_⟩
    · obtain ⟨l, hl, _⟩ := Audit.A4068.peak_existsX (n := n) (k := k) (F := F) (A := A)
        hF hS hI (by exact hfin.1)
      exact ⟨l, hl⟩
    · intro l hlast
      have h1 : 1 ≤ l := hlast.1
      have hcard : (A ∩ Audit.A4068s3.ground (2 * l - 1)).card = l := hlast.2.1
      have hmaxl : ∀ l', 1 ≤ l' → (A ∩ Audit.A4068s3.ground (2 * l' - 1)).card = l' → l' ≤ l := by
        intro l' h1' hc'
        by_contra hlt
        have hlt' : l < l' := by omega
        exact hlast.2.2 l' hlt' hc'
      have hres := H n k hk hn F hFsub hI' hS' hno A hAF hmax l h1 hcard hmaxl
      dsimp only at hres
      obtain ⟨hIres, hmaxres, hcardres⟩ := hres
      have hsubF' : (F \ Audit.A4068s3.subAFam n k A l) ∪
          Audit.A4068s3.subBFam n k A l ⊆ Audit.A4068s3.ksets n k := by
        intro X hX
        rcases Finset.mem_union.mp hX with hXF | hXB
        · exact hFsub (Finset.mem_sdiff.mp hXF).1
        · exact (Finset.mem_filter.mp hXB).1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hSw n k F A l]
        exact (hU n k _).mpr hsubF'
      · rw [hSw n k F A l]
        exact (hM _).mpr hIres
      · intro B hB
        rw [hSw n k F A l] at hB
        have hBU : B ∈ Audit.A4068s3.ksets n k := hsubF' hB
        have hAcard : A.card = k := (Finset.mem_powersetCard.mp (hFsub hAF)).2
        have hBcard : B.card = k := (Finset.mem_powersetCard.mp hBU).2
        exact (hBef B A (by rw [hBcard, hAcard])).mpr (hmaxres B hB)
      · rw [hSw n k F A l]
        exact hcardres

end Sub.S4500
