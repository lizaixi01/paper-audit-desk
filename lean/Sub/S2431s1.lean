import Mathlib
import Audit.A2431
import Audit.A2431s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2431s1

private def permToList (n : ℕ) (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i : Fin n => (π i).val)

private lemma permToList_injective (n : ℕ) : Function.Injective (permToList n) := by
  intro π₁ π₂ h
  have hf := List.ofFn_inj.mp h
  ext i
  exact congrFun hf i

private lemma permToList_length (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (permToList n π).length = n := by
  simp [permToList]

private lemma permToList_getElem_bang (n : ℕ) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (permToList n π)[k.val]! = (π k).val := by
  have hlt : k.val < (permToList n π).length := by
    rw [permToList_length]
    exact k.isLt
  rw [getElem!_pos (permToList n π) k.val hlt]
  simp [permToList]

private lemma insertEverywhere_length (x : ℕ) (l : List ℕ) :
    (Audit.A2431.insertEverywhere x l).length = l.length + 1 := by
  induction l with
  | nil => simp [Audit.A2431.insertEverywhere]
  | cons y ys ih => simp [Audit.A2431.insertEverywhere, ih]

private lemma insertEverywhere_perm (x : ℕ) (l m : List ℕ)
    (hm : m ∈ Audit.A2431.insertEverywhere x l) : m.Perm (x :: l) := by
  induction l generalizing m with
  | nil =>
    simp [Audit.A2431.insertEverywhere] at hm
    subst hm
    exact List.Perm.refl _
  | cons y ys ih =>
    simp only [Audit.A2431.insertEverywhere, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨m', hm', rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (ih m' hm')).trans (List.Perm.swap x y ys)

private lemma insertEverywhere_filter_ne (x : ℕ) (l m : List ℕ) (hx : x ∉ l)
    (hm : m ∈ Audit.A2431.insertEverywhere x l) :
    m.filter (fun z => decide (z ≠ x)) = l := by
  induction l generalizing m with
  | nil =>
    simp [Audit.A2431.insertEverywhere] at hm
    subst hm
    simp
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [Audit.A2431.insertEverywhere, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨m', hm', rfl⟩
    · have hys : ys.filter (fun z => decide (z ≠ x)) = ys :=
        List.filter_eq_self.mpr (fun z hz => decide_eq_true (fun h => hx.2 (h ▸ hz)))
      have hne : decide (y ≠ x) = true := decide_eq_true (Ne.symm hx.1)
      rw [List.filter_cons, decide_eq_false (not_not.mpr rfl)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons, hne]
      simp only [↓reduceIte]
      rw [hys]
    · have hne : decide (y ≠ x) = true := decide_eq_true (Ne.symm hx.1)
      rw [List.filter_cons, hne]
      simp only [↓reduceIte]
      exact congrArg (y :: ·) (ih m' hx.2 hm')

private lemma insertEverywhere_nodup (x : ℕ) (l : List ℕ) (hx : x ∉ l) :
    (Audit.A2431.insertEverywhere x l).Nodup := by
  induction l with
  | nil => simp [Audit.A2431.insertEverywhere]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [Audit.A2431.insertEverywhere, List.nodup_cons, List.mem_map]
    refine ⟨?_, (ih hx.2).map (fun _ _ h => List.tail_eq_of_cons_eq h)⟩
    rintro ⟨m', _, hcons⟩
    have hhead := congrArg List.head? hcons
    simp at hhead
    exact hx.1 hhead.symm

private lemma orderings_perm (l p : List ℕ) (hp : p ∈ Audit.A2431.orderings l) :
    p.Perm l := by
  induction l generalizing p with
  | nil =>
    simp [Audit.A2431.orderings] at hp
    subst hp
    exact List.Perm.refl _
  | cons x xs ih =>
    simp only [Audit.A2431.orderings, List.mem_flatMap] at hp
    rcases hp with ⟨m, hm, hp⟩
    exact (insertEverywhere_perm x m p hp).trans (List.Perm.cons x (ih m hm))

private lemma orderings_length (l : List ℕ) :
    (Audit.A2431.orderings l).length = l.length.factorial := by
  induction l with
  | nil => simp [Audit.A2431.orderings]
  | cons x xs ih =>
    simp only [Audit.A2431.orderings, List.length_flatMap, List.length_cons, Nat.factorial_succ]
    have hmap :
        (Audit.A2431.orderings xs).map (fun m => (Audit.A2431.insertEverywhere x m).length) =
          List.replicate (Audit.A2431.orderings xs).length (xs.length + 1) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro k hk
      simp only [List.mem_map] at hk
      rcases hk with ⟨m, hm, rfl⟩
      rw [insertEverywhere_length, (orderings_perm xs m hm).length_eq]
    rw [hmap, List.sum_replicate, smul_eq_mul, ih, mul_comm]

private lemma orderings_nodup (l : List ℕ) (hl : l.Nodup) :
    (Audit.A2431.orderings l).Nodup := by
  induction l with
  | nil => simp [Audit.A2431.orderings]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    simp only [Audit.A2431.orderings, List.nodup_flatMap]
    refine ⟨fun m hm => insertEverywhere_nodup x m
      (fun hxm => hl.1 ((orderings_perm xs m hm).mem_iff.mp hxm)), ?_⟩
    exact (ih hl.2).imp_of_mem (fun {m₁ m₂} hm₁ hm₂ hne p hp₁ hp₂ => by
      have h1 := insertEverywhere_filter_ne x m₁ p
        (fun hxm => hl.1 ((orderings_perm xs m₁ hm₁).mem_iff.mp hxm)) hp₁
      have h2 := insertEverywhere_filter_ne x m₂ p
        (fun hxm => hl.1 ((orderings_perm xs m₂ hm₂).mem_iff.mp hxm)) hp₂
      exact hne (h1.symm.trans h2))

private lemma orderings_toFinset_eq_image (n : ℕ) :
    (Audit.A2431.orderings (List.range n)).toFinset =
      Finset.univ.image (permToList n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [List.mem_toFinset] at hp
    have hperm : p.Perm (List.range n) := orderings_perm (List.range n) p hp
    have hlen : p.length = n := by rw [hperm.length_eq, List.length_range]
    have hnodup : p.Nodup := List.nodup_range.perm hperm.symm
    have hlt : ∀ i : Fin n, p[i.val]'(hlen ▸ i.isLt) < n := by
      intro i
      have hmem : p[i.val]'(hlen ▸ i.isLt) ∈ p := List.getElem_mem _
      exact List.mem_range.mp (hperm.mem_iff.mp hmem)
    let f : Fin n → Fin n := fun i => ⟨p[i.val]'(hlen ▸ i.isLt), hlt i⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : p[i.val]'(hlen ▸ i.isLt) = p[j.val]'(hlen ▸ j.isLt) :=
        congrArg Fin.val hij
      have hij_val : i.val = j.val := (hnodup.getElem_inj_iff).mp hval
      exact Fin.ext hij_val
    have hf_bij : Function.Bijective f :=
      Finite.injective_iff_bijective.mp hf_inj
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨π, ?_⟩
    apply List.ext_getElem
    · rw [permToList_length, hlen]
    · intro k hk₁ hk₂
      simp [permToList, π, f]
  · rw [Finset.card_image_of_injective _ (permToList_injective n), Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    rw [List.toFinset_card_of_nodup (orderings_nodup (List.range n) List.nodup_range)]
    rw [orderings_length, List.length_range]

private lemma meshNr12InBox_self_left (n : ℕ) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (a b : ℕ) : ¬ Audit.A2431s1.meshNr12InBox n π i j i a b := by
  intro ⟨h1, _⟩
  simp only [Fin.lt_def] at h1 hij
  split_ifs at h1 <;> omega

private lemma meshNr12InBox_self_right (n : ℕ) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (a b : ℕ) : ¬ Audit.A2431s1.meshNr12InBox n π i j j a b := by
  intro ⟨h1, _⟩
  simp only [Fin.lt_def] at h1 hij
  split_ifs at h1 <;> omega

private lemma mem_shadedBoxes_iff (ab : ℕ × ℕ) :
    ab ∈ Audit.A2431.shadedBoxes ↔ ab ∈ Audit.A2431s1.meshNr12Shading := by
  simp [Audit.A2431.shadedBoxes, Audit.A2431s1.meshNr12Shading]

private lemma occurrence_iff_meshNr12Occ (n : ℕ) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    Audit.A2431.occurrence (permToList n π) i.val j.val = true ↔
      Audit.A2431s1.meshNr12Occ n π i j := by
  simp only [Audit.A2431.occurrence, Audit.A2431s1.meshNr12Occ, permToList_length,
    permToList_getElem_bang, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨hij, hpij⟩, hall⟩
    refine ⟨hij, hpij, fun ab hab k hbox => ?_⟩
    by_cases hki : k = i
    · rw [hki] at hbox; exact meshNr12InBox_self_left n π i j hij ab.1 ab.2 hbox
    by_cases hkj : k = j
    · rw [hkj] at hbox; exact meshNr12InBox_self_right n π i j hij ab.1 ab.2 hbox
    have hk := hall k.val k.isLt
    rw [permToList_getElem_bang] at hk
    rcases hk with (h1 | h2) | hnot
    · exact hki (Fin.ext h1)
    · exact hkj (Fin.ext h2)
    · apply hnot
      rw [mem_shadedBoxes_iff]
      rcases hbox with ⟨hcol, hrow⟩
      have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      have hpki' : (π k).val ≠ (π i).val := fun h => hki (π.injective (Fin.ext h))
      have hpkj' : (π k).val ≠ (π j).val := fun h => hkj (π.injective (Fin.ext h))
      have hij' : i.val < j.val := hij
      have hpij' : (π i).val < (π j).val := hpij
      simp only [Fin.lt_def] at hcol hrow
      have hab_le : ab.1 ≤ 2 ∧ ab.2 ≤ 2 := by
        simp only [Audit.A2431s1.meshNr12Shading, Finset.mem_insert, Finset.mem_singleton] at hab
        rcases hab with rfl | rfl | rfl | rfl | rfl <;> decide
      have ha : Audit.A2431.meshColumn i.val j.val k.val = ab.1 := by
        simp only [Audit.A2431.meshColumn]
        split_ifs at hcol ⊢ <;> omega
      have hb : Audit.A2431.meshRow (π i).val (π j).val (π k).val = ab.2 := by
        simp only [Audit.A2431.meshRow]
        split_ifs at hrow ⊢ <;> omega
      rw [ha, hb]
      exact hab
  · rintro ⟨hij, hpij, hall⟩
    refine ⟨⟨hij, hpij⟩, fun kv hkv => ?_⟩
    let k : Fin n := ⟨kv, hkv⟩
    by_cases hki : k = i
    · exact Or.inl (Or.inl (congrArg Fin.val hki))
    by_cases hkj : k = j
    · exact Or.inl (Or.inr (congrArg Fin.val hkj))
    refine Or.inr ?_
    have hpk : (permToList n π)[kv]! = (π k).val := permToList_getElem_bang n π k
    rw [hpk, mem_shadedBoxes_iff]
    intro hmem
    apply hall _ hmem k
    have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
    have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    have hpki' : (π k).val ≠ (π i).val := fun h => hki (π.injective (Fin.ext h))
    have hpkj' : (π k).val ≠ (π j).val := fun h => hkj (π.injective (Fin.ext h))
    have hij' : i.val < j.val := hij
    have hpij' : (π i).val < (π j).val := hpij
    have hkv_eq : kv = k.val := rfl
    refine ⟨?_, ?_⟩
    · simp only [Audit.A2431.meshColumn, Fin.lt_def, hkv_eq]
      split_ifs <;> first | contradiction | omega
    · simp only [Audit.A2431.meshRow, Fin.lt_def]
      split_ifs <;> first | contradiction | omega

private lemma sum_map_range_eq_sum_fin (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i.val := by
  have h : ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp
  rw [h, Fin.sum_univ_eq_sum_range]

private lemma filter_range_length_eq_sum_fin (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ∑ i : Fin n, if f i.val then 1 else 0 := by
  have hlen : ∀ l : List ℕ, (l.filter f).length = (l.map (fun x => if f x then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases f a <;> simp [ih, Nat.add_comm]
  rw [hlen, sum_map_range_eq_sum_fin]

private lemma occurrences_eq_meshNr12Count (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Audit.A2431.occurrences (permToList n π) = Audit.A2431s1.meshNr12Count n π := by
  classical
  unfold Audit.A2431.occurrences Audit.A2431s1.meshNr12Count
  rw [permToList_length, sum_map_range_eq_sum_fin]
  simp_rw [filter_range_length_eq_sum_fin]
  have hsum :
      (∑ j : Fin n, ∑ i : Fin n,
        if Audit.A2431.occurrence (permToList n π) i.val j.val then 1 else 0) =
      (∑ q : Fin n × Fin n,
        if Audit.A2431s1.meshNr12Occ n π q.1 q.2 then 1 else 0) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : Audit.A2431s1.meshNr12Occ n π i j
    · have h' : Audit.A2431.occurrence (permToList n π) i.val j.val = true :=
        (occurrence_iff_meshNr12Occ n π i j).mpr h
      simp [h, h']
    · have h' : Audit.A2431.occurrence (permToList n π) i.val j.val = false := by
        cases hc : Audit.A2431.occurrence (permToList n π) i.val j.val
        · rfl
        · exact absurd ((occurrence_iff_meshNr12Occ n π i j).mp hc) h
      simp [h, h']
  rw [hsum, ← Finset.card_filter]
  rw [← Set.ncard_coe_finset (Finset.univ.filter (fun q : Fin n × Fin n =>
    Audit.A2431s1.meshNr12Occ n π q.1 q.2))]
  congr 1
  ext q
  simp

private lemma reportCount_eq_ncard (n k : ℕ) :
    Audit.A2431.reportCount n k =
      Set.ncard {π : Equiv.Perm (Fin n) | Audit.A2431s1.meshNr12Count n π = k} := by
  unfold Audit.A2431.reportCount
  have hnodup : (Audit.A2431.orderings (List.range n)).Nodup :=
    orderings_nodup (List.range n) List.nodup_range
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  rw [List.toFinset_filter, orderings_toFinset_eq_image]
  classical
  have hcard :
      ((Finset.univ.image (permToList n)).filter
        (fun p => (Audit.A2431.occurrences p == k) = true)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        Audit.A2431s1.meshNr12Count n π = k)).card := by
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injective _ (permToList_injective n)]
    congr 1
    ext π
    simp [occurrences_eq_meshNr12Count]
  rw [hcard, ← Set.ncard_coe_finset]
  congr 1
  ext π
  simp

theorem solution : Audit.A2431.claim_1 ↔ Audit.A2431s1.claim_1 := by
  unfold Audit.A2431.claim_1 Audit.A2431s1.claim_1
  simp only [reportCount_eq_ncard]

end Sub.S2431s1
