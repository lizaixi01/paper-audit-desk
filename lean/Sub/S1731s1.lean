import Mathlib
import Audit.A1731
import Audit.A1731s1

set_option autoImplicit false

namespace Sub.S1731s1

theorem aux_enum_unique {n k : Nat} {f g : Fin k → Fin n} (hf : StrictMono f)
    (hg : StrictMono g)
    (hr : ∀ x : Fin n, (∃ j, f j = x) ↔ ∃ j, g j = x) : f = g := by
  funext i
  have aux : ∀ f1 g1 : Fin k → Fin n, StrictMono f1 → StrictMono g1 →
      (∀ x : Fin n, (∃ j, f1 j = x) ↔ ∃ j, g1 j = x) → ¬ f1 i < g1 i := by
    intro f1 g1 hf1 hg1 hr1 hlt
    have hsub : (Finset.univ.filter (fun j => j ≤ i)).image f1 ⊆
        (Finset.univ.filter (fun j => j ≤ i)).image g1 := by
      intro x hx
      obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
      have hji : j ≤ i := (Finset.mem_filter.mp hj).2
      obtain ⟨t, ht⟩ := (hr1 (f1 j)).mp ⟨j, rfl⟩
      have hti : t ≤ i := by
        by_contra hcon
        push_neg at hcon
        have hgt : g1 i < g1 t := hg1 hcon
        have hfle : f1 j ≤ f1 i := hf1.monotone hji
        have hlt2 : f1 i < f1 j := by
          have htmp := lt_trans hlt hgt
          rw [ht] at htmp
          exact htmp
        exact lt_irrefl _ (lt_of_lt_of_le hlt2 hfle)
      have htA : t ∈ Finset.univ.filter (fun j => j ≤ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, hti⟩
      exact Finset.mem_image.mpr ⟨t, htA, ht.trans hjx⟩
    have hss : (Finset.univ.filter (fun j => j ≤ i)).image f1 ⊂
        (Finset.univ.filter (fun j => j ≤ i)).image g1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro heq
      have hmemG : g1 i ∈ (Finset.univ.filter (fun j => j ≤ i)).image g1 :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl i⟩, rfl⟩
      rw [← heq] at hmemG
      obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hmemG
      have hji : j ≤ i := (Finset.mem_filter.mp hj).2
      have hfle : f1 j ≤ f1 i := hf1.monotone hji
      have hlt2 : f1 j < g1 i := lt_of_le_of_lt hfle hlt
      rw [hjx] at hlt2
      exact lt_irrefl _ hlt2
    have hcardlt := Finset.card_lt_card hss
    rw [Finset.card_image_of_injective _ hf1.injective,
      Finset.card_image_of_injective _ hg1.injective] at hcardlt
    exact lt_irrefl _ hcardlt
  have h1 := aux f g hf hg hr
  have h2 := aux g f hg hf (fun x => (hr x).symm)
  exact le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)

theorem aux_range_order {n k : Nat} (S : Finset (Fin n)) (h : S.card = k) :
    ∀ x : Fin n, x ∈ S ↔ ∃ j : Fin k, S.orderEmbOfFin h j = x := by
  intro x
  have hmem : ∀ j : Fin k, S.orderEmbOfFin h j ∈ S :=
    fun j => Finset.orderEmbOfFin_mem S h j
  have hsm : StrictMono (S.orderEmbOfFin h) := (S.orderEmbOfFin h).strictMono
  have himage : Finset.univ.image (S.orderEmbOfFin h) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
      rw [← hj]
      exact hmem j
    · simp [Finset.card_image_of_injective _ hsm.injective, h]
  constructor
  · intro hx
    have hx2 : x ∈ Finset.univ.image (S.orderEmbOfFin h) := by
      rw [himage]
      exact hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    rw [← hj]
    exact hmem j

theorem aux_enum_unique_cast {n k1 k2 : Nat} {f : Fin k1 → Fin n} {g : Fin k2 → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (hk : k1 = k2)
    (hr : ∀ x : Fin n, (∃ j, f j = x) ↔ ∃ j, g j = x) :
    ∀ (j1 : Fin k1) (j2 : Fin k2), j1.val = j2.val → f j1 = g j2 := by
  intro j1 j2 hv
  have hg1 : StrictMono (fun j : Fin k1 => g (Fin.cast hk j)) := by
    intro a b hab
    apply hg
    exact hab
  have hr1 : ∀ x : Fin n, (∃ j, f j = x) ↔
      ∃ j, (fun j : Fin k1 => g (Fin.cast hk j)) j = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := (hr x).mp hx
      refine ⟨Fin.cast hk.symm j, ?_⟩
      have hcc : Fin.cast hk (Fin.cast hk.symm j) = j := by
        apply Fin.ext
        simp
      exact (congrArg g hcc).trans hj
    · intro hx
      obtain ⟨j, hj⟩ := hx
      apply (hr x).mpr
      exact ⟨Fin.cast hk j, hj⟩
  have heq := aux_enum_unique hf hg1 hr1
  have hj1 : f j1 = g (Fin.cast hk j1) := congrFun heq j1
  have hcc2 : Fin.cast hk j1 = j2 := by
    apply Fin.ext
    simp [hv]
  exact hj1.trans (congrArg g hcc2)

theorem aux_eq_order {n k : Nat} {S : Finset (Fin n)} {t : Fin k → Fin n}
    (ht : StrictMono t) (hcard : S.card = k)
    (hrange : ∀ x : Fin n, x ∈ S ↔ ∃ j, t j = x) {k1 : Nat} (h1 : S.card = k1) :
    ∀ (j : Fin k) (j' : Fin k1), j.val = j'.val → S.orderEmbOfFin h1 j' = t j := by
  intro j j' hv
  have hsm : StrictMono (S.orderEmbOfFin h1) := (S.orderEmbOfFin h1).strictMono
  have hr : ∀ x : Fin n, (∃ i, S.orderEmbOfFin h1 i = x) ↔ ∃ i, t i = x := by
    intro x
    constructor
    · intro hx
      exact (hrange x).mp ((aux_range_order S h1 x).mpr hx)
    · intro hx
      exact (aux_range_order S h1 x).mp ((hrange x).mpr hx)
  exact aux_enum_unique_cast hsm ht (h1.symm.trans hcard) hr j' j hv.symm

theorem aux_bases_eq {n k : Nat} {s : Fin k → Fin n} (hs : StrictMono s)
    {S : Finset (Fin n)} (hcard : S.card = k)
    (henum : ∀ (j : Fin k) (j' : Fin S.card), j.val = j'.val →
      S.orderEmbOfFin rfl j' = s j) :
    Audit.A1731.schubertBases s =
      (fun B => Audit.A1731s1.indVec n B) '' Audit.A1731s1.schubertBases n S := by
  ext x
  constructor
  · intro hx
    simp only [Audit.A1731.schubertBases, Set.mem_setOf_eq] at hx
    obtain ⟨t, htmono, htles, htx⟩ := hx
    have htcardk : (Finset.univ.image t).card = k := by
      simp [Finset.card_image_of_injective _ htmono.injective]
    have htcardS : (Finset.univ.image t).card = S.card := by
      rw [htcardk, hcard]
    have hrange_t : ∀ y : Fin n, y ∈ Finset.univ.image t ↔ ∃ j, t j = y := by
      intro y
      constructor
      · intro hy
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    refine ⟨Finset.univ.image t, ?_, ?_⟩
    · show (Finset.univ.image t).card = S.card ∧
        ∀ h : (Finset.univ.image t).card = S.card, ∀ i : Fin S.card,
          (Finset.univ.image t).orderEmbOfFin h i ≤ S.orderEmbOfFin rfl i
      refine ⟨htcardS, ?_⟩
      intro hTcard j'
      have h1 := aux_eq_order htmono htcardk hrange_t hTcard (Fin.cast hcard j') j' (by simp)
      have h2 := henum (Fin.cast hcard j') j' (by simp)
      exact (le_of_eq h1).trans ((htles (Fin.cast hcard j')).trans (le_of_eq h2.symm))
    · funext i
      by_cases hi : i ∈ Finset.univ.image t
      · have hex : ∃ j, t j = i := (hrange_t i).mp hi
        have hone : Audit.A1731s1.indVec n (Finset.univ.image t) i = 1 := by
          simp [Audit.A1731s1.indVec, hi]
        exact hone.trans ((if_pos hex).symm.trans (htx i).symm)
      · have hnex : ¬ ∃ j, t j = i := fun h => hi ((hrange_t i).mpr h)
        have hzero : Audit.A1731s1.indVec n (Finset.univ.image t) i = 0 := by
          simp [Audit.A1731s1.indVec, hi]
        exact hzero.trans ((if_neg hnex).symm.trans (htx i).symm)
  · intro hx
    obtain ⟨T, hT, hxT⟩ := hx
    simp only [Audit.A1731s1.schubertBases, Set.mem_setOf_eq] at hT
    obtain ⟨hTcard, hTle⟩ := hT
    simp only [Audit.A1731.schubertBases, Set.mem_setOf_eq]
    refine ⟨fun j : Fin k => T.orderEmbOfFin hTcard (Fin.cast hcard.symm j), ?_, ?_, ?_⟩
    · intro a b hab
      apply (T.orderEmbOfFin hTcard).strictMono
      exact hab
    · intro j
      exact le_trans (hTle hTcard (Fin.cast hcard.symm j))
        (le_of_eq (henum j (Fin.cast hcard.symm j) (by simp)))
    · intro i
      have hiff : (∃ j, (fun j : Fin k => T.orderEmbOfFin hTcard (Fin.cast hcard.symm j)) j = i) ↔
          i ∈ T := by
        constructor
        · rintro ⟨j, hj⟩
          rw [← hj]
          exact Finset.orderEmbOfFin_mem T hTcard _
        · intro hi
          obtain ⟨j', hj'⟩ := (aux_range_order T hTcard i).mp hi
          refine ⟨Fin.cast hcard j', ?_⟩
          have hcc : Fin.cast hcard.symm (Fin.cast hcard j') = j' := by
            apply Fin.ext
            simp
          exact (congrArg (T.orderEmbOfFin hTcard) hcc).trans hj'
      by_cases hi : i ∈ T
      · have hex : ∃ j, (fun j : Fin k => T.orderEmbOfFin hTcard (Fin.cast hcard.symm j)) j = i :=
          hiff.mpr hi
        have hone : Audit.A1731s1.indVec n T i = 1 := by
          simp [Audit.A1731s1.indVec, hi]
        exact (congrFun hxT.symm i).trans (hone.trans (if_pos hex).symm)
      · have hnex : ¬ ∃ j, (fun j : Fin k => T.orderEmbOfFin hTcard (Fin.cast hcard.symm j)) j = i :=
          fun h => hi (hiff.mp h)
        have hzero : Audit.A1731s1.indVec n T i = 0 := by
          simp [Audit.A1731s1.indVec, hi]
        exact (congrFun hxT.symm i).trans (hzero.trans (if_neg hnex).symm)

theorem aux_region_eq {n k : Nat} {s : Fin k → Fin n} {S : Finset (Fin n)}
    (hcard : S.card = k)
    (henum : ∀ (j : Fin k) (j' : Fin S.card), j.val = j'.val →
      S.orderEmbOfFin rfl j' = s j) :
    Audit.A1731.printedRegion s =
      { x : Fin n → ℝ |
        (∀ i, 0 ≤ x i) ∧ (∑ i, x i = (S.card : ℝ)) ∧
        ∀ j : Fin S.card, ((j.val + 1 : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.univ.filter (fun i => i ≤ S.orderEmbOfFin rfl j), x i } := by
  ext x
  simp only [Audit.A1731.printedRegion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, hsum, hbound⟩
    refine ⟨h0, ?_, ?_⟩
    · rw [hsum, hcard]
    · intro j'
      have hj := hbound (Fin.cast hcard j')
      have h2 : S.orderEmbOfFin rfl j' = s (Fin.cast hcard j') := henum _ _ (by simp)
      simpa [h2] using hj
  · rintro ⟨h0, hsum, hbound⟩
    refine ⟨h0, ?_, ?_⟩
    · rw [hsum, hcard]
    · intro j
      have hj := hbound (Fin.cast hcard.symm j)
      have h2 : S.orderEmbOfFin rfl (Fin.cast hcard.symm j) = s j :=
        henum j _ (by simp)
      simpa [h2] using hj

theorem solution : Audit.A1731.claim_1 ↔ Audit.A1731s1.claim_1 := by
  constructor
  · intro hA n S
    have hA' := hA n S.card (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl).strictMono
    have henum : ∀ (j : Fin S.card) (j' : Fin S.card), j.val = j'.val →
        S.orderEmbOfFin rfl j' = S.orderEmbOfFin rfl j := by
      intro j j' hv
      have hEq : j' = j := Fin.ext hv.symm
      rw [hEq]
    show convexHull ℝ ((fun B => Audit.A1731s1.indVec n B) '' Audit.A1731s1.schubertBases n S) = _
    rw [← aux_bases_eq (S := S) (S.orderEmbOfFin rfl).strictMono rfl henum, hA',
      aux_region_eq (S := S) (s := S.orderEmbOfFin rfl) rfl henum]
  · intro hB n k s hs
    have hcard : (Finset.univ.image s).card = k := by
      simp [Finset.card_image_of_injective _ hs.injective]
    have hrange_s : ∀ x : Fin n, x ∈ Finset.univ.image s ↔ ∃ j, s j = x := by
      intro y
      constructor
      · intro hy
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    have henum : ∀ (j : Fin k) (j' : Fin (Finset.univ.image s).card), j.val = j'.val →
        (Finset.univ.image s).orderEmbOfFin rfl j' = s j :=
      aux_eq_order hs hcard hrange_s rfl
    have hB' := hB n (Finset.univ.image s)
    rw [aux_bases_eq hs hcard henum, aux_region_eq hcard henum]
    exact hB'

end Sub.S1731s1
