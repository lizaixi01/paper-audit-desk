import Mathlib
import Audit.A2374

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8242

open Audit.A2374

open Finset

private def grid (n : ℕ) : List Vertex :=
  ((List.range 3).map fun i => (List.range n).map (i, ·)).flatten

private def metric (n i j : ℕ) (v : Vertex) :=
  cyclicDist 3 i v.1 + cyclicDist n j v.2

private def accepts (n : ℕ) (L : List Vertex) : Bool :=
  (grid n).all fun (i,j) =>
    L.contains (i,j) || L.any (fun v => metric n i j v == 1) ||
      (L.filter fun v => metric n i j v == 2).length >= 2

private def valid (n : ℕ) (S : Finset Vertex) : Prop :=
  ∀ i < 3, ∀ j < n, (i,j) ∈ S ∨ (∃ v ∈ S, metric n i j v = 1) ∨
    2 ≤ (S.filter (fun v => metric n i j v = 2)).card

private lemma pick_iff (k : ℕ) (L V : List Vertex) :
    L ∈ pick k V ↔ L.Sublist V ∧ L.length = k := by
  induction V generalizing k L with
  | nil => cases k <;> cases L <;> simp [pick]
  | cons v V ih =>
    cases k with
    | zero => cases L <;> simp [pick]
    | succ k =>
      rw [pick,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
      constructor
      · rintro (⟨hs,hl⟩ | ⟨T,ht,rfl⟩)
        · exact ⟨.inl hs,hl⟩
        obtain ⟨hs,hl⟩ := (ih _ _).mp ht
        exact ⟨.inr ⟨T,rfl,hs⟩,by simp [hl]⟩
      · rintro ⟨hs | ⟨T,rfl,ht⟩,hl⟩
        · exact .inl ⟨hs,hl⟩
        exact .inr ⟨T,(ih _ _).mpr ⟨ht,by simpa using hl⟩,rfl⟩

private lemma mem_grid (n : ℕ) (v : Vertex) :
    v ∈ grid n ↔ v.1 < 3 ∧ v.2 < n := by
  obtain ⟨x,y⟩ := v
  simp [grid]

private lemma nodup_grid (n : ℕ) : (grid n).Nodup := by
  have hr (i : ℕ) : ((List.range n).map (i, ·)).Nodup :=
    List.nodup_range.map fun _ _ h => congrArg Prod.snd h
  have he : List.range 3 = [0,1,2] := by decide
  simp only [grid,he,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.nodup_append,hr,true_and]
  simp
  intro a ha b c h h'
  omega

private lemma accept_iff {n : ℕ} {L : List Vertex} (h : L.Sublist (grid n)) :
    accepts n L = true ↔ valid n L.toFinset := by
  have hn := h.nodup (nodup_grid n)
  have hf (i j : ℕ) : (L.filter (fun v => metric n i j v == 2)).length =
      (L.toFinset.filter (fun v => metric n i j v = 2)).card := by
    rw [←List.toFinset_card_of_nodup (hn.filter _),List.toFinset_filter]
    simp
  simp only [accepts,List.all_eq_true,Prod.forall,mem_grid,Bool.or_eq_true,
    List.contains_iff_mem,List.any_eq_true,beq_iff_eq,decide_eq_true_eq,hf,valid,List.mem_toFinset,
    or_assoc]
  exact ⟨fun h i hi j hj => h i j ⟨hi,hj⟩,fun h i j e => h i e.1 j e.2⟩

private def evenRow (n : ℕ) : List Vertex :=
  ((List.range n).filter (fun j => j%2 == 0)).map (0, ·)

private lemma even_pick (n : ℕ) : evenRow n ∈ pick ((n+1)/2) (grid n) := by
  rw [pick_iff]
  constructor
  · have h : (evenRow n).Sublist ((List.range n).map (0, ·)) :=
      List.filter_sublist.map _
    have he : List.range 3 = [0,1,2] := by decide
    simp only [grid,he,List.map_cons,List.flatten_cons]
    exact h.trans (List.sublist_append_left _ _)
  · unfold evenRow
    rw [List.length_map]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.filter_append,List.length_append,ih]
      by_cases he : n%2=0
      · simp [he]; omega
      · simp [he]; omega

private lemma row_mem {n j : ℕ} (hj : j < n) (he : j%2 = 0) :
    (0,j) ∈ (evenRow n).toFinset := by simp [evenRow,hj,he]

private lemma upper {n : ℕ} (hn : 3 ≤ n) : valid n (evenRow n).toFinset := by
  intro i hi j hj
  by_cases h : j%2 = 0
  · by_cases hi' : i = 0
    · exact .inl (hi'.symm ▸ row_mem hj h)
    exact .inr (.inl ⟨(0,j),row_mem hj h,by simp [metric,cyclicDist]; omega⟩)
  let b := if j+1=n then 0 else j+1
  have hb : b < n ∧ b%2 = 0 ∧ b ≠ j-1 ∧ cyclicDist n j b = 1 := by
    simp only [b,cyclicDist]
    split_ifs <;> omega
  have ha := row_mem (n := n) (j := j-1) (by omega) (by omega)
  have hc := row_mem hb.1 hb.2.1
  have hd : cyclicDist n j (j-1) = 1 := by simp only [cyclicDist]; omega
  by_cases hi' : i = 0
  · exact .inr (.inl ⟨(0,j-1),ha,by simp [metric,hi',hd,show cyclicDist 3 0 0 = 0 by rfl]⟩)
  have hr : cyclicDist 3 i 0 = 1 := by simp only [cyclicDist]; omega
  right; right
  have hs : ({(0,b),(0,j-1)} : Finset Vertex) ⊆
      (evenRow n).toFinset.filter (fun v => metric n i j v = 2) := by
    exact insert_subset (mem_filter.mpr ⟨hc,by simp [metric,hr,hb.2.2.2]⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨ha,by simp [metric,hr,hd]⟩))
  simpa [hb.2.2.1] using card_le_card hs

private def col (S : Finset Vertex) (j : ℕ) := S.filter fun v => v.2 = j

private lemma col_iff {S : Finset Vertex} {j : ℕ} {v : Vertex} :
    v ∈ col S j ↔ v ∈ S ∧ v.2 = j := mem_filter

private def within (n j a b c d : ℕ) : Prop :=
  ∀ y < n, cyclicDist n j y ≤ 2 →
    y = j ∨ (cyclicDist n j y = 1 ∧ (y = a ∨ y = b)) ∨
      (cyclicDist n j y = 2 ∧ (y = c ∨ y = d))

private lemma around_nat {n a b c d j : ℕ} (hj : j<n) (ha : a<n) (hb : b<n)
    (hc : c<n) (hd : d<n)
    (h1 : j+1=b ∨ j+1=n ∧ b=0) (h2 : b+1=d ∨ b+1=n ∧ d=0)
    (h3 : a+1=j ∨ a+1=n ∧ j=0) (h4 : c+1=a ∨ c+1=n ∧ a=0) :
    within n j a b c d := by
  intro y hy ht
  have casesDist : (j ≤ y ∧ (cyclicDist n j y = y-j ∨
        cyclicDist n j y = n-(y-j))) ∨
      (y ≤ j ∧ (cyclicDist n j y = j-y ∨
        cyclicDist n j y = n-(j-y))) := by
    rcases le_total j y with h | h
    · left; refine ⟨h,?_⟩
      simp only [cyclicDist,min_eq_left h,max_eq_right h]
      exact min_choice _ _
    · right; refine ⟨h,?_⟩
      simp only [cyclicDist,min_eq_right h,max_eq_left h]
      exact min_choice _ _
  omega

private lemma around {n : ℕ} [NeZero n] (j : Fin n) :
    within n j.val (j-1).val (j+1).val (j-1-1).val (j+1+1).val := by
  have next (u : Fin n) :
      u.val+1 = (u+1).val ∨ u.val+1 = n ∧ (u+1).val = 0 := by
    cases n with
    | zero => exact Fin.elim0 u
    | succ n =>
      rw [Fin.val_add_one]
      split
      next h => rw [h,Fin.val_last]; omega
      next => exact Or.inl rfl
  have h1 := next j
  have h2 := next (j+1)
  have h3 := next (j-1)
  have h4 := next (j-1-1)
  rw [sub_add_cancel] at h3 h4
  exact around_nat j.isLt (j-1).isLt (j+1).isLt (j-1-1).isLt (j+1+1).isLt h1 h2 h3 h4

private lemma within_swap {n j a b c d : ℕ} (h : within n j a b c d) :
    within n j b a d c := by
  intro y hy hd
  simpa only [or_comm (a := y=a) (b := y=b),or_comm (a := y=c) (b := y=d)] using h y hy hd

private lemma free_row {S : Finset Vertex} {a d : ℕ}
    (ha : (col S a).card ≤ 1) (hd : (col S d).card ≤ 1) :
    ∃ r < 3, ∀ v ∈ S, v.2 = a ∨ v.2 = d → v.1 ≠ r := by
  let F := (col S a ∪ col S d).image Prod.fst
  have hf : F.card < (range 3).card := by
    rw [card_range]
    have : F.card ≤ (col S a).card + (col S d).card :=
      card_image_le.trans (card_union_le _ _)
    omega
  obtain ⟨r,hr,hno⟩ := exists_mem_notMem_of_card_lt_card hf
  refine ⟨r,mem_range.mp hr,?_⟩
  intro v hv he hh
  apply hno
  exact mem_image.mpr ⟨v,mem_union.mpr (he.imp (fun e => col_iff.mpr ⟨hv,e⟩)
    (fun e => col_iff.mpr ⟨hv,e⟩)),hh⟩

private lemma no_column {S : Finset Vertex} {j : ℕ} (h : (col S j).card = 0)
    {v : Vertex} (hv : v ∈ S) (he : v.2 = j) : False := by
  have hm : v ∈ col S j := col_iff.mpr ⟨hv,he⟩
  rw [card_eq_zero.mp h] at hm
  exact notMem_empty _ hm

-- If j and b are empty adjacent columns, and the two flanking columns
-- a and d have at most one mark each, then a and its outer neighbour c
-- must both be occupied. Choose a row missed by the two flanks.
private lemma outer_pair {n j a b c d : ℕ} {S : Finset Vertex}
    (hv : valid n S) (hs : ∀ v ∈ S, v.1 < 3 ∧ v.2 < n)
    (hj : j < n) (hw : within n j a b c d)
    (h0 : (col S j).card = 0) (h1 : (col S b).card = 0)
    (ha : (col S a).card ≤ 1) (hd : (col S d).card ≤ 1) :
    0 < (col S a).card ∧ 0 < (col S c).card := by
  obtain ⟨r,hr,hrow⟩ := free_row ha hd
  have only (v : Vertex) (hm : v ∈ S) (ht : metric n r j v ≤ 2) :
      metric n r j v = 2 ∧ (v ∈ col S a ∨ v = (r,c)) := by
    obtain ⟨hx,hy⟩ := hs _ hm
    unfold metric at ht ⊢
    have he : cyclicDist 3 r v.1 = 0 → v.1 = r := by
      simp only [cyclicDist]
      omega
    rcases hw _ hy (by omega) with h | ⟨h,g|g⟩ | ⟨h,g|g⟩
    · exact (no_column h0 hm h).elim
    · have hne := hrow _ hm (Or.inl g)
      exact ⟨by omega,.inl (col_iff.mpr ⟨hm,g⟩)⟩
    · exact (no_column h1 hm g).elim
    · exact ⟨by omega,.inr (Prod.ext (he (by omega)) g)⟩
    · exact (hrow _ hm (Or.inr g) (he (by omega))).elim
  rcases hv r hr j hj with h | ⟨v,hm,he⟩ | h
  · exact (no_column h0 h rfl).elim
  · have := (only _ hm (by omega)).1
    omega
  let D := S.filter (fun v => metric n r j v = 2)
  change 2 ≤ D.card at h
  have hp (v : Vertex) (hm : v ∈ D) : v ∈ col S a ∨ v = (r,c) :=
    (only _ (mem_filter.mp hm).1 (mem_filter.mp hm).2.le).2
  constructor
  · by_contra! he
    have hsub : D ⊆ {(r,c)} := by
      intro v hm
      apply mem_singleton.mpr
      exact (hp v hm).resolve_left fun h' =>
        no_column (Nat.eq_zero_of_le_zero he) (col_iff.mp h').1 (col_iff.mp h').2
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  · by_contra! he
    have hsub : D ⊆ col S a := by
      intro v hm
      exact (hp v hm).resolve_right fun h' => no_column (Nat.eq_zero_of_le_zero he)
        (mem_filter.mp hm).1 (congrArg Prod.snd h')
    have := card_le_card hsub
    omega

private def fullPair {n : ℕ} [NeZero n] (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  if 0 < f i ∧ 0 < f (i+1) then 1 else 0

private def extra {n : ℕ} (f : Fin n → ℕ) (i : Fin n) := f i - 1

-- Each empty adjacent pair can charge two units to one extra mark
-- on a flank, or one unit to each of the two outer occupied pairs.
private lemma local_charge {n : ℕ} [NeZero n] {S : Finset Vertex}
    (hv : valid n S) (hs : ∀ v ∈ S, v.1 < 3 ∧ v.2 < n)
    (i : Fin n) :
    let f := fun t : Fin n => (col S t.val).card
    2 + 2*fullPair f i + 2*extra f i + 2*extra f (i+1) ≤
      2*f i + 2*f (i+1) + fullPair f (i-1-1) + fullPair f (i+1+1) +
      2*extra f (i-1) + 2*extra f (i+1+1) := by
  intro f
  have h : f i = 0 → f (i+1) = 0 → f (i-1) ≤ 1 → f (i+1+1) ≤ 1 →
      0 < f (i-1) ∧ 0 < f (i-1-1) ∧ 0 < f (i+1+1) ∧ 0 < f (i+1+1+1) := by
    intro he he' hL hR
    have h1 := outer_pair hv hs i.isLt (around i) he he' hL hR
    have hw := within_swap (around (i+1))
    rw [add_sub_cancel_right] at hw
    have h2 := outer_pair hv hs (i+1).isLt hw he' he hR hL
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩
  unfold fullPair extra
  rw [sub_add_cancel]
  split_ifs <;> omega

private lemma lower {n : ℕ} [NeZero n] {S : Finset Vertex}
    (hv : valid n S) (hs : ∀ v ∈ S, v.1 < 3 ∧ v.2 < n) :
    (n+1)/2 ≤ S.card := by
  let f := fun t : Fin n => (col S t.val).card
  have hc : (∑ i, f i) = S.card := by
    unfold f
    rw [Fin.sum_univ_eq_sum_range (fun i => (col S i).card)]
    unfold col
    rw [sum_card_fiberwise_eq_card_filter S (range n) Prod.snd,
      filter_true_of_mem (fun v h => mem_range.mpr (hs _ h).2)]
  have A (g : Fin n → ℕ) : (∑ i, g (i+1)) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) g
  have B (g : Fin n → ℕ) : (∑ i, g (i-1)) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin n)) g
  have A2 (g : Fin n → ℕ) : (∑ i, g (i+1+1)) = ∑ i, g i :=
    (A (fun i => g (i+1))).trans (A g)
  have B2 (g : Fin n → ℕ) : (∑ i, g (i-1-1)) = ∑ i, g i :=
    (B (fun i => g (i-1))).trans (B g)
  have h := sum_le_sum (s := univ) (fun (i : Fin n) _ => local_charge hv hs i)
  dsimp only at h
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [A (extra f),A f,B2 (fullPair f),A2 (fullPair f),B (extra f),A2 (extra f)] at h
  unfold f at h hc
  rw [hc] at h
  omega

theorem prove_claim_1 : Audit.A2374.claim_1 := by
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  let k := (n+1)/2
  change ((pick k (grid n)).any (accepts n) &&
    (List.range k).all fun j => !(pick j (grid n)).any (accepts n)) = true
  rw [Bool.and_eq_true,List.any_eq_true,List.all_eq_true]
  refine ⟨⟨evenRow n,even_pick n,(accept_iff ((pick_iff _ _ _).mp (even_pick n)).1).mpr
    (upper hn)⟩,?_⟩
  intro j hj
  have hj' := List.mem_range.mp hj
  cases hm : (pick j (grid n)).any (accepts n)
  · rfl
  exfalso
  obtain ⟨L,hL,hA⟩ := List.any_eq_true.mp hm
  obtain ⟨hs,hsz⟩ := (pick_iff _ _ _).mp hL
  have hfin (v : Vertex) (h : v ∈ L.toFinset) : v.1 < 3 ∧ v.2 < n :=
    (mem_grid _ _).mp (hs.subset (List.mem_toFinset.mp h))
  have hb := lower ((accept_iff hs).mp hA) hfin
  rw [List.toFinset_card_of_nodup (hs.nodup (nodup_grid n)),hsz] at hb
  exact hj'.not_ge hb

end Sub.S8242
