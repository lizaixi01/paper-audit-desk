import Mathlib
import Audit.A3526
import Audit.A3526s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s38

theorem solution : Audit.A3526.claim_38 ↔ Audit.A3526s38.claim_1 := by
  classical
  let toN : ∀ m : ℕ, Fin m ↪ ℕ :=
    fun m => ⟨fun x => x.val + 1, fun _ _ h => Fin.ext (Nat.succ.inj h)⟩
  let dropSet : ∀ m : ℕ, Finset ℕ → Finset (Fin m) :=
    fun m A => Finset.univ.filter (fun x : Fin m => x.val + 1 ∈ A)
  have hlift_sub : ∀ (m : ℕ) (A : Finset (Fin m)), A.map (toN m) ⊆ Finset.Icc 1 m := by
    intro m A y hy
    simp only [Finset.mem_map, toN, Function.Embedding.coeFn_mk] at hy
    rcases hy with ⟨x, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos x.val, x.isLt⟩
  have hlift_drop : ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 m →
      (dropSet m A).map (toN m) = A := by
    intro m A hA
    ext y
    simp only [Finset.mem_map, dropSet, Finset.mem_filter, Finset.mem_univ, true_and,
      toN, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hyI := Finset.mem_Icc.mp (hA hy)
      refine ⟨⟨y - 1, Nat.lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt hyI.1)) hyI.2⟩, ?_,
        Nat.sub_add_cancel hyI.1⟩
      change y - 1 + 1 ∈ A
      rw [Nat.sub_add_cancel hyI.1]
      exact hy
  have hdrop_lift : ∀ (m : ℕ) (A : Finset (Fin m)), dropSet m (A.map (toN m)) = A := by
    intro m A
    ext x
    simp only [dropSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      toN, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h : y = x := Fin.ext (Nat.succ.inj hyx)
      rwa [← h]
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hlift_inj : ∀ (m : ℕ), Function.Injective (fun A : Finset (Fin m) => A.map (toN m)) := by
    intro m A B h
    exact (hdrop_lift m A).symm.trans ((congrArg (dropSet m) h).trans (hdrop_lift m B))
  have hlift_disj : ∀ (m : ℕ) (A B : Finset (Fin m)),
      Disjoint (A.map (toN m)) (B.map (toN m)) ↔ Disjoint A B := by
    intro m A B
    simp only [Finset.disjoint_left, Finset.mem_map, toN, Function.Embedding.coeFn_mk]
    constructor
    · intro h x hxA hxB
      exact h ⟨x, hxA, rfl⟩ ⟨x, hxB, rfl⟩
    · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have hab : a = b := Fin.ext (Nat.succ.inj hba.symm)
      subst hab
      exact h ha hb
  have hlift_sub_iff : ∀ (m : ℕ) (A B : Finset (Fin m)),
      A.map (toN m) ⊆ B.map (toN m) ↔ A ⊆ B := by
    intro m A B
    constructor
    · intro h x hx
      rcases Finset.mem_map.mp (h (Finset.mem_map_of_mem (toN m) hx)) with ⟨y, hy, hxy⟩
      have heq : y = x := (toN m).injective hxy
      rwa [← heq]
    · intro h
      exact Finset.map_subset_map.mpr h
  let liftSetEmb : ∀ m : ℕ, Finset (Fin m) ↪ Finset ℕ :=
    fun m => ⟨fun A => A.map (toN m), hlift_inj m⟩
  let dropFam : ∀ m : ℕ, Finset (Finset ℕ) → Finset (Finset (Fin m)) :=
    fun m F => Finset.univ.filter (fun A : Finset (Fin m) => A.map (toN m) ∈ F)
  have hlift_dropFam : ∀ (m : ℕ) (F : Finset (Finset ℕ)),
      (∀ A ∈ F, A ⊆ Finset.Icc 1 m) → (dropFam m F).map (liftSetEmb m) = F := by
    intro m F hF
    ext A
    simp only [Finset.mem_map, dropFam, Finset.mem_filter, Finset.mem_univ, true_and,
      liftSetEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact hB
    · intro hA
      refine ⟨dropSet m A, ?_, hlift_drop m A (hF A hA)⟩
      rw [hlift_drop m A (hF A hA)]
      exact hA
  have hG_sub : ∀ (m k : ℕ) (G' : Finset (Finset (Fin m))),
      (∀ A ∈ G', A.card = k) → G'.map (liftSetEmb m) ⊆ Audit.A3526.kSubsets m k := by
    intro m k G' hG' A hA
    simp only [Finset.mem_map, liftSetEmb, Function.Embedding.coeFn_mk] at hA
    rcases hA with ⟨B, hBG', rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨hlift_sub m B, by rw [Finset.card_map]; exact hG' B hBG'⟩
  have hcard_Iic : ∀ (k : ℕ) (i : Fin k), (Finset.Iic i).card = i.val + 1 := by
    intro k i
    let valEmb : Fin k ↪ ℕ := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
    have hset : (Finset.Iic i).map valEmb = Finset.range (i.val + 1) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_Iic, Finset.mem_range, valEmb,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact Nat.lt_succ_of_le (Fin.le_def.mp hj)
      · intro hx
        have hle : x ≤ i.val := Nat.lt_succ_iff.mp hx
        exact ⟨⟨x, Nat.lt_of_le_of_lt hle i.isLt⟩, Fin.le_def.mpr hle, rfl⟩
    rw [← Finset.card_map valEmb, hset, Finset.card_range]
  have hcard_Iio : ∀ (k : ℕ) (i : Fin k), (Finset.Iio i).card = i.val := by
    intro k i
    let valEmb : Fin k ↪ ℕ := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
    have hset : (Finset.Iio i).map valEmb = Finset.range i.val := by
      ext x
      simp only [Finset.mem_map, Finset.mem_Iio, Finset.mem_range, valEmb,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact Fin.lt_def.mp hj
      · intro hx
        exact ⟨⟨x, Nat.lt_trans hx i.isLt⟩, Fin.lt_def.mpr hx, rfl⟩
    rw [← Finset.card_map valEmb, hset, Finset.card_range]
  have hle_ord : ∀ (k : ℕ) (p q : Fin k → ℕ),
      StrictMono p → StrictMono q → (∀ i, ∃ j, p i = q j) →
      ∀ i : Fin k, q i ≤ p i := by
    intro k p q hp hq hpq i
    rcases hpq i with ⟨j, hij⟩
    have hsub : (Finset.Iic i).image p ⊆ (Finset.Iic j).image q := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      rcases hpq a with ⟨b, hab⟩
      refine Finset.mem_image.mpr ⟨b, Finset.mem_Iic.mpr ?_, hab.symm⟩
      exact hq.le_iff_le.mp (by rw [← hab, ← hij]; exact hp.monotone (Finset.mem_Iic.mp ha))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hp.injective,
        Finset.card_image_of_injective _ hq.injective,
        hcard_Iic k i, hcard_Iic k j] at hc
    have hij_le : i ≤ j := Fin.le_def.mpr (Nat.le_of_succ_le_succ hc)
    rw [hij]
    exact hq.monotone hij_le
  have hord_map : ∀ (m k : ℕ) (A : Finset (Fin m)) (hA : A.card = k)
      (hA' : (A.map (toN m)).card = k) (i : Fin k),
      (A.map (toN m)).orderEmbOfFin hA' i = (A.orderEmbOfFin hA i).val + 1 := by
    intro m k A hA hA' i
    let p : Fin k → ℕ := fun j => (A.map (toN m)).orderEmbOfFin hA' j
    let q : Fin k → ℕ := fun j => (A.orderEmbOfFin hA j).val + 1
    have hp : StrictMono p := ((A.map (toN m)).orderEmbOfFin hA').strictMono
    have hq : StrictMono q := fun _ _ hab => Nat.succ_lt_succ ((A.orderEmbOfFin hA).strictMono hab)
    have hpq : ∀ a, ∃ b, p a = q b := by
      intro a
      have hmem : p a ∈ A.map (toN m) := Finset.orderEmbOfFin_mem (A.map (toN m)) hA' a
      rcases Finset.mem_map.mp hmem with ⟨y, hyA, hya⟩
      have hrange : y ∈ Set.range (A.orderEmbOfFin hA) := by
        rw [Finset.range_orderEmbOfFin A hA]
        exact hyA
      rcases hrange with ⟨b, rfl⟩
      exact ⟨b, hya.symm⟩
    have hqp : ∀ b, ∃ a, q b = p a := by
      intro b
      have hmem : q b ∈ A.map (toN m) :=
        Finset.mem_map.mpr ⟨A.orderEmbOfFin hA b, Finset.orderEmbOfFin_mem A hA b, rfl⟩
      have hrange : q b ∈ Set.range ((A.map (toN m)).orderEmbOfFin hA') := by
        rw [Finset.range_orderEmbOfFin (A.map (toN m)) hA']
        exact hmem
      rcases hrange with ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
    exact le_antisymm (hle_ord k q p hq hp hqp i) (hle_ord k p q hp hq hpq i)
  have hcard_filt : ∀ (m k : ℕ) (S : Finset (Fin m)) (hS : S.card = k) (x : Fin m),
      (S.filter fun y => y ≤ x).card =
        (Finset.univ.filter fun i : Fin k => S.orderEmbOfFin hS i ≤ x).card := by
    intro m k S hS x
    let e := S.orderEmbOfFin hS
    have hset : S.filter (fun y => y ≤ x) =
        (Finset.univ.filter fun i : Fin k => e i ≤ x).image e := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hyS, hyx⟩
        have hmem : y ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin S hS]
          exact hyS
        rcases hmem with ⟨i, rfl⟩
        exact ⟨i, hyx, rfl⟩
      · rintro ⟨i, hix, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem S hS i, hix⟩
    rw [hset, Finset.card_image_of_injective _ e.injective]
  have hshift_iff : ∀ (m : ℕ) (A B : Finset (Fin m)),
      Audit.A3526.shiftLt (A.map (toN m)) (B.map (toN m)) ↔
        A ≠ B ∧ Audit.A3526s38.shiftsLe A B := by
    intro m A B
    constructor
    · rintro ⟨k, hA', hB', hne, hle⟩
      have hA : A.card = k := by rwa [Finset.card_map] at hA'
      have hB : B.card = k := by rwa [Finset.card_map] at hB'
      refine ⟨fun h => hne (by rw [h]), hA.trans hB.symm, fun x => ?_⟩
      let eA := A.orderEmbOfFin hA
      let eB := B.orderEmbOfFin hB
      have he : ∀ i : Fin k, eA i ≤ eB i := by
        intro i
        have h1 := hord_map m k A hA hA' i
        have h2 := hord_map m k B hB hB' i
        have hi := hle i
        rw [h1, h2] at hi
        exact Fin.le_def.mpr (Nat.le_of_succ_le_succ hi)
      rw [hcard_filt m k A hA x, hcard_filt m k B hB x]
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_trans (he i) hi
    · rintro ⟨hne, hcard, hle⟩
      let k := A.card
      have hA : A.card = k := rfl
      have hB : B.card = k := hcard.symm
      have hA' : (A.map (toN m)).card = k := by rw [Finset.card_map]
      have hB' : (B.map (toN m)).card = k := by rw [Finset.card_map, hB]
      refine ⟨k, hA', hB', fun h => hne (hlift_inj m h), fun i => ?_⟩
      let eA := A.orderEmbOfFin hA
      let eB := B.orderEmbOfFin hB
      rw [hord_map m k A hA hA' i, hord_map m k B hB hB' i]
      apply Nat.succ_le_succ
      change (eA i).val ≤ (eB i).val
      rw [← Fin.le_def]
      by_contra hlt_not
      have hlt : eB i < eA i := lt_of_not_ge hlt_not
      let x := eB i
      have hsubB : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin k => eB j ≤ x) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact eB.monotone (Finset.mem_Iic.mp hj)
      have hsubA : Finset.univ.filter (fun j : Fin k => eA j ≤ x) ⊆ Finset.Iio i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Iio.mpr (eA.lt_iff_lt.mp (lt_of_le_of_lt hj hlt))
      have hboundB : i.val + 1 ≤ (B.filter fun y => y ≤ x).card := by
        rw [hcard_filt m k B hB x, ← hcard_Iic k i]
        exact Finset.card_le_card hsubB
      have hboundA : (A.filter fun y => y ≤ x).card ≤ i.val := by
        rw [hcard_filt m k A hA x, ← hcard_Iio k i]
        exact Finset.card_le_card hsubA
      exact Nat.not_succ_le_self i.val (le_trans (le_trans hboundB (hle x)) hboundA)
  have hinit_iff : ∀ (m k : ℕ) (G : Finset (Finset (Fin m))),
      (∀ F ∈ G, F.card = k) →
      (Audit.A3526.isInitial m k (G.map (liftSetEmb m)) ↔ Audit.A3526s38.isInitial k G) := by
    intro m k G hGcard
    constructor
    · rintro ⟨_, hcl⟩ A B hAcard hBG hsh
      by_cases hAB : A = B
      · rwa [hAB]
      · have hsh' : Audit.A3526.shiftLt (A.map (toN m)) (B.map (toN m)) :=
          (hshift_iff m A B).mpr ⟨hAB, hsh⟩
        have hBG' : B.map (toN m) ∈ G.map (liftSetEmb m) :=
          Finset.mem_map.mpr ⟨B, hBG, rfl⟩
        have hAG' : A.map (toN m) ∈ G.map (liftSetEmb m) :=
          hcl (A.map (toN m)) (B.map (toN m)) hBG' (hlift_sub m A) hsh'
        rcases Finset.mem_map.mp hAG' with ⟨C, hCG, hCA⟩
        have heq : C = A := hlift_inj m hCA
        rwa [← heq]
    · intro hinit
      refine ⟨hG_sub m k G hGcard, ?_⟩
      intro A' B' hB'G hA'sub hsh'
      rcases Finset.mem_map.mp hB'G with ⟨B, hBG, rfl⟩
      let A := dropSet m A'
      have hAA' : A.map (toN m) = A' := hlift_drop m A' hA'sub
      rw [← hAA'] at hsh' ⊢
      have hsh : A ≠ B ∧ Audit.A3526s38.shiftsLe A B := (hshift_iff m A B).mp hsh'
      have hAcard : A.card = k := by
        rw [hsh.2.1]
        exact hGcard B hBG
      exact Finset.mem_map.mpr ⟨A, hinit A B hAcard hBG hsh.2, rfl⟩
  have hshadow : ∀ (m k : ℕ) (G : Finset (Finset (Fin m))),
      (Audit.A3526s38.shadow k G).map (liftSetEmb m) =
        Audit.A3526.shadow k (G.map (liftSetEmb m)) := by
    intro m k G
    ext H'
    unfold Audit.A3526s38.shadow Audit.A3526.shadow
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_powersetCard, liftSetEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨H, ⟨hHcard, F, hFG, hHF⟩, rfl⟩
      exact ⟨F.map (toN m), ⟨F, hFG, rfl⟩, Finset.map_subset_map.mpr hHF,
        by rw [Finset.card_map]; exact hHcard⟩
    · rintro ⟨F', ⟨F, hFG, rfl⟩, hH'F, hH'card⟩
      let H := dropSet m H'
      have hHH' : H.map (toN m) = H' := hlift_drop m H' (Finset.Subset.trans hH'F (hlift_sub m F))
      refine ⟨H, ⟨?_, F, hFG, ?_⟩, hHH'⟩
      · rw [← Finset.card_map (toN m), hHH']
        exact hH'card
      · rw [← hlift_sub_iff m H F, hHH']
        exact hH'F
  have hmatch_iff : ∀ (m : ℕ) (H : Finset (Finset (Fin m))) (s : ℕ),
      Audit.A3526.matchNum (H.map (liftSetEmb m)) ≤ s ↔
        Audit.A3526s38.noMatchingOfSize H s := by
    intro m H s
    unfold Audit.A3526.matchNum Audit.A3526s38.noMatchingOfSize
    rw [Finset.sup_le_iff]
    constructor
    · intro h M hMH hMdisj
      let M' := M.map (liftSetEmb m)
      have hM'mem : M' ∈ (H.map (liftSetEmb m)).powerset.filter
          (fun N => ∀ A ∈ N, ∀ B ∈ N, A ≠ B → Disjoint A B) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.map_subset_map.mpr hMH), ?_⟩
        intro A' hA' B' hB' hne
        rcases Finset.mem_map.mp hA' with ⟨A, hA, rfl⟩
        rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
        have hAB : A ≠ B := fun heq => hne (by rw [heq])
        exact (hlift_disj m A B).mpr (hMdisj A hA B hB hAB)
      have hle := h M' hM'mem
      rwa [Finset.card_map] at hle
    · intro h M' hM'mem
      have hM'p := Finset.mem_filter.mp hM'mem
      have hM'sub : M' ⊆ H.map (liftSetEmb m) := Finset.mem_powerset.mp hM'p.1
      have hM'disj := hM'p.2
      have hM'Icc : ∀ A ∈ M', A ⊆ Finset.Icc 1 m := by
        intro A hA
        rcases Finset.mem_map.mp (hM'sub hA) with ⟨B, _, rfl⟩
        exact hlift_sub m B
      let M := dropFam m M'
      have hMM' : M.map (liftSetEmb m) = M' := hlift_dropFam m M' hM'Icc
      have hMsub : M ⊆ H := by
        intro A hA
        have hmem : A.map (toN m) ∈ H.map (liftSetEmb m) := hM'sub (Finset.mem_filter.mp hA).2
        rcases Finset.mem_map.mp hmem with ⟨B, hBH, hBA⟩
        have heq : B = A := hlift_inj m hBA
        rwa [← heq]
      have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
        intro A hA B hB hne
        have hA' : A.map (toN m) ∈ M' := (Finset.mem_filter.mp hA).2
        have hB' : B.map (toN m) ∈ M' := (Finset.mem_filter.mp hB).2
        have hne' : A.map (toN m) ≠ B.map (toN m) := fun heq => hne (hlift_inj m heq)
        exact (hlift_disj m A B).mp (hM'disj _ hA' _ hB' hne')
      have hle := h M hMsub hMdisj
      rw [← hMM', Finset.card_map]
      exact hle
  have hresShadow : ∀ (m k s : ℕ) (G : Finset (Finset (Fin m))),
      2 ≤ k → 1 ≤ s → (∀ F ∈ G, F.card = k) →
      (Audit.A3526s38.restrictedShadow k s G).map (liftSetEmb m) =
        Audit.A3526.resShadow k s (G.map (liftSetEmb m)) := by
    intro m k s G hk _ hGcard
    have hpref : ∀ (F : Finset (Fin m)) (i : ℕ), 1 ≤ i →
        ((F.map (toN m)) ∩ Finset.Icc 1 (i * (s + 1) - 1)).card =
          (F.filter fun x => x.val + 1 < i * (s + 1)).card := by
      intro F i hi
      have hpos : 1 ≤ i * (s + 1) := Nat.mul_pos hi (Nat.succ_pos s)
      have hset : F.map (toN m) ∩ Finset.Icc 1 (i * (s + 1) - 1) =
          (F.filter fun x => x.val + 1 < i * (s + 1)).map (toN m) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter,
          Finset.mem_Icc, toN, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨x, hxF, rfl⟩, ⟨_, hle⟩⟩
          exact ⟨x, ⟨hxF, Nat.lt_of_le_of_lt hle (Nat.pred_lt (Nat.ne_of_gt hpos))⟩, rfl⟩
        · rintro ⟨x, ⟨hxF, hlt⟩, rfl⟩
          exact ⟨⟨x, hxF, rfl⟩, ⟨Nat.succ_pos x.val, Nat.le_sub_one_of_lt hlt⟩⟩
      rw [hset, Finset.card_map]
    have htail : ∀ (F : Finset (Fin m)) (i : ℕ), 1 ≤ i →
        Audit.A3526.iIndex k s (F.map (toN m)) = i →
        Audit.A3526.tail k s (F.map (toN m)) = (Audit.A3526s38.tailOf s i F).map (toN m) := by
      intro F i hi hidx
      have hpos : 1 ≤ i * (s + 1) := Nat.mul_pos hi (Nat.succ_pos s)
      unfold Audit.A3526.tail Audit.A3526s38.tailOf
      rw [hidx]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
        Finset.mem_Icc, toN, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, hxF, rfl⟩, hnot⟩
        have hnotle : ¬(x.val + 1 ≤ i * (s + 1) - 1) :=
          fun hle => hnot ⟨Nat.succ_pos x.val, hle⟩
        have hge : i * (s + 1) ≤ x.val + 1 := by
          have hlt : i * (s + 1) - 1 < x.val + 1 := Nat.lt_of_not_ge hnotle
          have h1 : i * (s + 1) - 1 + 1 ≤ x.val + 1 := Nat.succ_le_of_lt hlt
          rwa [Nat.sub_add_cancel hpos] at h1
        exact ⟨x, ⟨hxF, hge⟩, rfl⟩
      · rintro ⟨x, ⟨hxF, hge⟩, rfl⟩
        refine ⟨⟨x, hxF, rfl⟩, fun h => ?_⟩
        exact Nat.not_lt_of_ge hge (Nat.lt_of_le_of_lt h.2 (Nat.pred_lt (Nat.ne_of_gt hpos)))
    have hpred : ∀ (F' : Finset (Fin m)), F'.card = k - 1 →
        ((∃ F ∈ G, Audit.A3526.tail k s (F.map (toN m)) ⊆ F'.map (toN m) ∧
            F'.map (toN m) ⊆ F.map (toN m)) ↔
         (∃ F ∈ G, ∃ i : ℕ, Audit.A3526s38.isMaxIdx s F i ∧
            Audit.A3526s38.tailOf s i F ⊆ F' ∧ F' ⊆ F)) := by
      intro F' hF'card
      constructor
      · rintro ⟨F, hFG, htailSub, hsub⟩
        let S := (Finset.Ico 1 k).filter (fun j =>
          j + 1 ≤ ((F.map (toN m)) ∩ Finset.Icc 1 (j * (s + 1) - 1)).card)
        have hSeq : Audit.A3526.iIndex k s (F.map (toN m)) = S.sup id := by
          unfold Audit.A3526.iIndex
          exact congrArg (fun T : Finset ℕ => T.sup id) (by ext j; simp only [S, Finset.mem_filter])
        by_cases hS : S.Nonempty
        · let i := S.max' hS
          have hiS : i ∈ S := Finset.max'_mem S hS
          have hidx : Audit.A3526.iIndex k s (F.map (toN m)) = i := by
            rw [hSeq]
            apply le_antisymm
            · exact Finset.sup_le fun j hj => Finset.le_max' S j hj
            · exact Finset.le_sup (f := id) hiS
          have hiMem := Finset.mem_filter.mp hiS
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hiMem.1).1
          have hi_ge : i + 1 ≤ (F.filter fun x => x.val + 1 < i * (s + 1)).card := by
            rw [← hpref F i hi1]
            exact hiMem.2
          have hi_max : ∀ j : ℕ, i < j →
              (F.filter fun x => x.val + 1 < j * (s + 1)).card < j + 1 := by
            intro j hj
            by_cases hjk : j < k
            · by_contra hnot
              have hge : j + 1 ≤ (F.filter fun x => x.val + 1 < j * (s + 1)).card :=
                Nat.le_of_not_lt hnot
              have hj1 : 1 ≤ j := le_trans hi1 (le_of_lt hj)
              have hjS : j ∈ S := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hjk⟩, ?_⟩
                rw [hpref F j hj1]
                exact hge
              exact Nat.not_lt_of_ge (Finset.le_max' S j hjS) hj
            · have hfc : (F.filter fun x => x.val + 1 < j * (s + 1)).card ≤ k :=
                le_trans (Finset.card_filter_le _ _) (le_of_eq (hGcard F hFG))
              exact Nat.lt_succ_of_le (le_trans hfc (Nat.le_of_not_lt hjk))
          refine ⟨F, hFG, i, ⟨hi1, hi_ge, hi_max⟩, ?_, (hlift_sub_iff m F' F).mp hsub⟩
          rw [← hlift_sub_iff m (Audit.A3526s38.tailOf s i F) F', ← htail F i hi1 hidx]
          exact htailSub
        · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          have hidx0 : Audit.A3526.iIndex k s (F.map (toN m)) = 0 := by
            rw [hSeq, hSempty, Finset.sup_empty]
            rfl
          have htail0 : Audit.A3526.tail k s (F.map (toN m)) = F.map (toN m) := by
            unfold Audit.A3526.tail
            rw [hidx0]
            simp only [zero_mul, Nat.zero_sub,
              Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sdiff_empty]
          rw [htail0] at htailSub
          have hcard_le : (F.map (toN m)).card ≤ (F'.map (toN m)).card :=
            Finset.card_le_card htailSub
          rw [Finset.card_map, Finset.card_map, hGcard F hFG, hF'card] at hcard_le
          exact (Nat.not_lt_of_ge hcard_le
            (Nat.pred_lt (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hk)))).elim
      · rintro ⟨F, hFG, i, ⟨hi1, hi_ge, hi_max⟩, htailSub, hsub⟩
        let S := (Finset.Ico 1 k).filter (fun j =>
          j + 1 ≤ ((F.map (toN m)) ∩ Finset.Icc 1 (j * (s + 1) - 1)).card)
        have hSeq : Audit.A3526.iIndex k s (F.map (toN m)) = S.sup id := by
          unfold Audit.A3526.iIndex
          exact congrArg (fun T : Finset ℕ => T.sup id) (by ext j; simp only [S, Finset.mem_filter])
        have hfc : (F.filter fun x => x.val + 1 < i * (s + 1)).card ≤ k :=
          le_trans (Finset.card_filter_le _ _) (le_of_eq (hGcard F hFG))
        have hik : i < k := le_trans hi_ge hfc
        have hiS : i ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hik⟩, ?_⟩
          rw [hpref F i hi1]
          exact hi_ge
        have hidx : Audit.A3526.iIndex k s (F.map (toN m)) = i := by
          rw [hSeq]
          apply le_antisymm
          · apply Finset.sup_le
            intro j hjS
            have hjMem := Finset.mem_filter.mp hjS
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjMem.1).1
            by_contra hnot
            have hij : i < j := Nat.lt_of_not_ge hnot
            have hlt := hi_max j hij
            have hge : j + 1 ≤ (F.filter fun x => x.val + 1 < j * (s + 1)).card := by
              rw [← hpref F j hj1]
              exact hjMem.2
            exact Nat.not_lt_of_ge hge hlt
          · exact Finset.le_sup (f := id) hiS
        refine ⟨F, hFG, ?_, (hlift_sub_iff m F' F).mpr hsub⟩
        rw [htail F i hi1 hidx]
        exact (hlift_sub_iff m (Audit.A3526s38.tailOf s i F) F').mpr htailSub
    ext H'
    unfold Audit.A3526s38.restrictedShadow Audit.A3526.resShadow
    rw [← hshadow m k G]
    simp only [Finset.mem_map, Finset.mem_filter, liftSetEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨F', ⟨hF'sh, hF'p⟩, rfl⟩
      refine ⟨⟨F', hF'sh, rfl⟩, ?_⟩
      have hF'card : F'.card = k - 1 := (Finset.mem_filter.mp hF'sh).2.1
      rcases (hpred F' hF'card).mpr hF'p with ⟨F, hFG, ht, hs'⟩
      exact ⟨F.map (toN m), ⟨F, hFG, rfl⟩, ht, hs'⟩
    · rintro ⟨⟨F', hF'sh, rfl⟩, ⟨F0, ⟨F, hFG, rfl⟩, ht, hs'⟩⟩
      have hF'card : F'.card = k - 1 := (Finset.mem_filter.mp hF'sh).2.1
      exact ⟨F', ⟨hF'sh, (hpred F' hF'card).mp ⟨F, hFG, ht, hs'⟩⟩, rfl⟩
  constructor
  · intro h38 m k s hk hs G hGcard hinit hmatch
    have hinit' : Audit.A3526.isInitial m k (G.map (liftSetEmb m)) :=
      (hinit_iff m k G hGcard).mpr hinit
    have hmatch' : Audit.A3526.matchNum (Audit.A3526.shadow k (G.map (liftSetEmb m))) ≤ s := by
      rw [← hshadow m k G]
      exact (hmatch_iff m (Audit.A3526s38.shadow k G) s).mpr hmatch
    have h := h38 m k s hk hs (G.map (liftSetEmb m)) hinit' hmatch'
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.le_of_succ_le hk), Nat.cast_one]
    have hres_card : (Audit.A3526.resShadow k s (G.map (liftSetEmb m))).card =
        (Audit.A3526s38.restrictedShadow k s G).card := by
      rw [← hresShadow m k s G hk hs hGcard, Finset.card_map]
    rw [hk1, hres_card, Finset.card_map] at h
    exact ⟨fun i hi1 hi2 => (h.1 i hi1 hi2).1,
      (h.1 1 (le_refl 1) (Nat.le_sub_one_of_lt hk)).2,
      h.2⟩
  · intro h1 m k s hk hs G hinit hmatch
    let G' := dropFam m G
    have hGsubIcc : ∀ F ∈ G, F ⊆ Finset.Icc 1 m :=
      fun F hF => (Finset.mem_powersetCard.mp (hinit.1 hF)).1
    have hGeq : G'.map (liftSetEmb m) = G := hlift_dropFam m G hGsubIcc
    have hG'card : ∀ F ∈ G', F.card = k := by
      intro F hF
      rw [← Finset.card_map (toN m)]
      exact (Finset.mem_powersetCard.mp (hinit.1 (Finset.mem_filter.mp hF).2)).2
    have hinit' : Audit.A3526s38.isInitial k G' :=
      (hinit_iff m k G' hG'card).mp (by rwa [hGeq])
    have hmatch' : Audit.A3526s38.noMatchingOfSize (Audit.A3526s38.shadow k G') s :=
      (hmatch_iff m (Audit.A3526s38.shadow k G') s).mp (by rw [hshadow m k G', hGeq]; exact hmatch)
    have h := h1 m k s hk hs G' hG'card hinit' hmatch'
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.le_of_succ_le hk), Nat.cast_one]
    have hres_card : (Audit.A3526.resShadow k s G).card =
        (Audit.A3526s38.restrictedShadow k s G').card := by
      rw [← hGeq, ← hresShadow m k s G' hk hs hG'card, Finset.card_map]
    rw [hk1, hres_card, ← hGeq, Finset.card_map]
    exact ⟨fun i hi1 hi2 => ⟨h.1 i hi1 hi2, h.2.1⟩, h.2.2⟩

end Sub.S3526s38
