import Mathlib
import Audit.A7271

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8254

open Audit.A7271

open Finset
open scoped Classical

variable {n : ℕ}

private noncomputable def inside (G : Net n) (A : Finset (Fin n)) :=
  G.edgeFinset.filter (fun e => e.toFinset ⊆ A)

private noncomputable def links (G : Net n) (A B : Finset (Fin n)) :=
  (A ×ˢ B).filter (fun e => G.Adj e.1 e.2)

private lemma mem_inside {G : Net n} {A : Finset (Fin n)} {u v : Fin n} :
    s(u,v) ∈ inside G A ↔ G.Adj u v ∧ u ∈ A ∧ v ∈ A := by
  simp only [inside,mem_filter,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨he,h (by simp),h (by simp)⟩
  rintro ⟨he,hu,hv⟩
  refine ⟨he,?_⟩
  intro w hw
  rw [Sym2.mem_toFinset,Sym2.mem_iff] at hw
  rcases hw with rfl | rfl <;> assumption

private lemma mem_links {G : Net n} {A B : Finset (Fin n)} {e : Fin n × Fin n} :
    e ∈ links G A B ↔ e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2 := by
  simp only [links,mem_filter,mem_product,and_assoc]

private lemma inside_card (G : Net n) (A : Finset (Fin n)) :
    (inside G A).card = (G.induce (A : Set (Fin n))).edgeSet.ncard := by
  unfold inside
  rw [SimpleGraph.card_filter_edgeFinset_toFinset_subset,SimpleGraph.edgeFinset_card,
    Set.fintypeCard_eq_ncard]

private lemma connected_size {G : Net n} {A : Finset (Fin n)}
    (h : (G.induce (A : Set (Fin n))).Connected) :
    A.card ≤ (inside G A).card + 1 := by
  have hc := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,show Fintype.card (A : Set (Fin n)) = A.card by simp,Nat.card_eq_fintype_card,
    Set.fintypeCard_eq_ncard] at hc
  rwa [inside_card]

private lemma sparse_size {G : Net n} {w : ℕ} (h : fewCycles G w)
    (A : Finset (Fin n)) (ha : A.Nonempty) :
    (inside G A).card + 1 ≤ A.card + w := by
  obtain ⟨F,_,hf,_,he⟩ := h
  have hsub : inside G A ⊆ inside F A ∪ (G.edgeSet \ F.edgeSet).toFinset := by
    intro e h'
    obtain ⟨hg,hs⟩ := mem_filter.mp h'
    rw [SimpleGraph.mem_edgeFinset] at hg
    by_cases hm : e ∈ F.edgeSet
    · exact mem_union_left _ (mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hm,hs⟩)
    exact mem_union_right _ (Set.mem_toFinset.mpr ⟨hg,hm⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [←Set.ncard_eq_toFinset_card',inside_card F] at hc
  let _ : Nonempty (A : Set (Fin n)) := by obtain ⟨v,hv⟩ := ha; exact ⟨⟨v,hv⟩⟩
  have hb := (hf.induce (A : Set (Fin n))).ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card,show Fintype.card (A : Set (Fin n)) = A.card by simp] at hb
  omega

private lemma add_block (G : Net n) {A B : Finset (Fin n)} (h : Disjoint A B) :
    (inside G A).card + (inside G B).card + (links G A B).card ≤
      (inside G (A ∪ B)).card := by
  let f (e : Fin n × Fin n) := s(e.1,e.2)
  have inj : Set.InjOn f ↑(links G A B) := by
    intro e he g hg heq
    rcases Sym2.eq_iff.mp heq with ⟨h1,h2⟩ | ⟨h1,_⟩
    · exact Prod.ext h1 h2
    exact (disjoint_left.mp h (mem_links.mp he).1 (h1.symm ▸ (mem_links.mp hg).2.1)).elim
  have hab : Disjoint (inside G A) (inside G B) := by
    apply disjoint_left.mpr
    intro e he hg
    induction e using Sym2.inductionOn with
    | _ a b => exact disjoint_left.mp h (mem_inside.mp he).2.1 (mem_inside.mp hg).2.1
  have hlink : Disjoint (inside G A ∪ inside G B) ((links G A B).image f) := by
    apply disjoint_left.mpr
    intro e he hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨ha,hb,_⟩ := mem_links.mp hp
    rcases mem_union.mp he with hm | hm
    · exact disjoint_left.mp h (mem_inside.mp hm).2.2 hb
    · exact disjoint_left.mp h ha (mem_inside.mp hm).2.1
  rw [←card_union_of_disjoint hab,←card_image_of_injOn inj,←card_union_of_disjoint hlink]
  apply card_le_card
  intro e he
  rcases mem_union.mp he with he | he
  · rw [inside,mem_filter]
    rcases mem_union.mp he with hm | hm
    · exact ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.trans subset_union_left⟩
    · exact ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.trans subset_union_right⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hb,hg⟩ := mem_links.mp hp
  exact mem_inside.mpr ⟨hg,mem_union_left _ ha,mem_union_right _ hb⟩

-- Add pairwise disjoint connected pieces. A piece C contributes at
-- least |C|-1 internal edges, besides its links to the common base.
private lemma account {ι : Type} (G : Net n) (T : Finset (Fin n))
    (C : ι → Finset (Fin n)) (I : Finset ι)
    (ht : ∀ i ∈ I, Disjoint T (C i))
    (hc : ∀ i ∈ I, (G.induce (C i : Set (Fin n))).Connected)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j)) :
    ∃ U, T ⊆ U ∧ (∀ v ∈ U, v ∈ T ∨ ∃ i ∈ I, v ∈ C i) ∧
      (inside G T).card + (∑ i ∈ I, (links G T (C i)).card) + U.card ≤
        (inside G U).card + T.card + I.card := by
  induction I using Finset.induction_on with
  | empty => exact ⟨T,Subset.refl _,fun _ h => .inl h,by simp⟩
  | @insert a I ha ih =>
    have hsub : I ⊆ insert a I := subset_insert _ _
    obtain ⟨U,hTU,hU,he⟩ := ih (fun i hi => ht _ (hsub hi))
      (fun i hi => hc _ (hsub hi)) (fun i hi j hj => hd _ (hsub hi) _ (hsub hj))
    have hdis : Disjoint U (C a) := by
      apply disjoint_left.mpr
      intro v hv hw
      rcases hU _ hv with hv' | ⟨i,hi,hv'⟩
      · exact disjoint_left.mp (ht _ (mem_insert_self _ _)) hv' hw
      · exact disjoint_left.mp (hd _ (hsub hi) _ (mem_insert_self _ _)
          (fun h => ha (h ▸ hi))) hv' hw
    refine ⟨U ∪ C a,hTU.trans subset_union_left,?_,?_⟩
    · intro v hv
      rcases mem_union.mp hv with h | h
      · rcases hU _ h with h' | ⟨i,hi,hv'⟩
        · exact .inl h'
        · exact .inr ⟨i,hsub hi,hv'⟩
      exact .inr ⟨a,mem_insert_self _ _,h⟩
    have hlink : links G T (C a) ⊆ links G U (C a) := fun e h =>
      mem_links.mpr ⟨hTU (mem_links.mp h).1,(mem_links.mp h).2⟩
    have h1 := card_le_card hlink
    have h2 := add_block G hdis
    have h3 := connected_size (hc a (mem_insert_self _ _))
    rw [card_union_of_disjoint hdis,sum_insert ha,card_insert_of_notMem ha]
    omega

private lemma links_total {ι : Type} {G : Net n} {w : ℕ} (hf : fewCycles G w)
    {T : Finset (Fin n)} (ht : (G.induce (T : Set (Fin n))).Connected)
    (C : ι → Finset (Fin n)) (I : Finset ι)
    (htc : ∀ i ∈ I, Disjoint T (C i))
    (hc : ∀ i ∈ I, (G.induce (C i : Set (Fin n))).Connected)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j)) :
    (∑ i ∈ I, (links G T (C i)).card) ≤ w + I.card := by
  obtain ⟨U,hU,_,he⟩ := account G T C I htc hc hd
  obtain ⟨v⟩ := ht.nonempty
  have h1 := sparse_size hf U ⟨v.val,hU v.property⟩
  have h2 := connected_size ht
  omega

private lemma links_one {G : Net n} {w : ℕ} (hf : fewCycles G w)
    {T C : Finset (Fin n)} (hd : Disjoint T C)
    (hc : (G.induce (C : Set (Fin n))).Connected) :
    (links G T C).card + (inside G T).card ≤ w + T.card := by
  obtain ⟨v⟩ := hc.nonempty
  have h1 := sparse_size hf (T ∪ C) ⟨v.val,mem_union_right _ v.property⟩
  have h2 := connected_size hc
  have h3 := add_block G hd
  rw [card_union_of_disjoint hd] at h1
  omega

private lemma adj_keep {G : Net n} {T : Set (Fin n)} {i j : Fin n} :
    (keep G T).Adj i j ↔ i ∈ T ∧ j ∈ T ∧ G.Adj i j := by
  rw [keep,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,h | ⟨hj,hi,he⟩⟩
    · exact h
    · exact ⟨hi,hj,he.symm⟩
  exact fun h => ⟨h.2.2.ne,Or.inl h⟩

private lemma ball_connected {l R : ℕ} (G : Net n) (o : Fin n) (hl : l ≤ R) :
    ((ballG G o R).induce (ballV G o l)).Connected := by
  let T := ballV G o l
  have ho : o ∈ T := by simp [T,ballV]
  have hr (v : T) : (G.induce T).Reachable ⟨o,ho⟩ v := by
    have hv : G.edist o v.val ≤ l := v.property
    obtain ⟨p,hp⟩ := (SimpleGraph.reachable_of_edist_ne_top
      (hv.trans_lt (ENat.natCast_lt_top _)).ne).exists_walk_length_eq_edist
    have hmem (w : Fin n) (hw : w ∈ p.support) : w ∈ T := by
      apply le_trans (SimpleGraph.edist_le (p.takeUntil w hw))
      exact (ENat.natCast_le_natCast.mpr (p.length_takeUntil_le_length hw)).trans (hp.le.trans hv)
    exact ⟨p.induce T hmem⟩
  let _ : Nonempty T := ⟨⟨o,ho⟩⟩
  have hc : (G.induce T).Connected := ⟨fun u v => (hr u).symm.trans (hr v)⟩
  have hs : T ⊆ ballV G o R := fun _ h => le_trans h (ENat.natCast_le_natCast.mpr hl)
  exact hc.mono (fun {u v} h => adj_keep.mpr ⟨hs u.property,hs v.property,h⟩)

private noncomputable def block (G : Net n) (T : Set (Fin n)) (x : Fin n) :=
  (componentOf (outside G T) x).toFinset

private lemma in_block {G : Net n} {T : Set (Fin n)} {x y : Fin n} :
    y ∈ block G T x ↔ (outside G T).Reachable x y := Set.mem_toFinset

private lemma block_connected (G : Net n) (T : Set (Fin n)) (x : Fin n) :
    (G.induce (block G T x : Set (Fin n))).Connected := by
  let D := outside G T
  have he : (block G T x : Set (Fin n)) = (D.connectedComponentMk x).supp := by
    ext y
    rw [mem_coe,in_block,SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm,fun h => h.symm⟩
  rw [he]
  have hc : (D.induce (D.connectedComponentMk x).supp).Connected :=
    (D.connectedComponentMk x).maximal_connected_induce_supp.1
  exact hc.mono (fun {u v} e => (adj_keep.mp (show D.Adj u.val v.val from e)).2.2)

private lemma block_disjoint (G : Net n) (T : Set (Fin n)) {x : Fin n} (hx : x ∉ T) :
    Disjoint T.toFinset (block G T x) := by
  apply disjoint_left.mpr
  intro y hy h
  rw [in_block,SimpleGraph.reachable_iff_reflTransGen] at h
  have hn : y ∉ T := by
    clear hy
    induction h with
    | refl => exact hx
    | tail _ e _ => exact (adj_keep.mp e).2.1
  exact hn (Set.mem_toFinset.mp hy)

private lemma lost_degree (G : Net n) (T : Set (Fin n)) {y : Fin n} (hy : y ∉ T) :
    deg G y - deg (outside G T) y =
      (T.toFinset.filter (fun u => G.Adj u y)).card := by
  let N := (G.neighborSet y).toFinset
  have a : N.filter (· ∈ T) = T.toFinset.filter (fun u => G.Adj u y) := by
    ext u
    simp only [N,mem_filter,Set.mem_toFinset,SimpleGraph.mem_neighborSet]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  have b : N.filter (· ∉ T) = ((outside G T).neighborSet y).toFinset := by
    ext u
    rw [mem_filter,Set.mem_toFinset,Set.mem_toFinset,SimpleGraph.mem_neighborSet,
      SimpleGraph.mem_neighborSet,outside,adj_keep,Set.mem_compl_iff,Set.mem_compl_iff]
    tauto
  have h := card_filter_add_card_filter_not (s := N) (· ∈ T)
  rw [a,b] at h
  unfold N at h
  rw [deg,deg,Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
  omega

private lemma deficit_is_links (G : Net n) (T : Set (Fin n)) {x : Fin n} (hx : x ∉ T) :
    (∑ y ∈ (componentOf (outside G T) x).toFinset, (deg G y - deg (outside G T) y)) =
      (links G T.toFinset (block G T x)).card := by
  rw [links,card_filter,sum_product,sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have hyt : y ∉ T := fun h => disjoint_left.mp (block_disjoint G T hx)
    (Set.mem_toFinset.mpr h) hy
  rw [lost_degree G T hyt,card_filter]

theorem prove_claim_8 : Audit.A7271.claim_8 := by
  intro n d w R l G o _ _
  dsimp only
  intro h
  let B := ballG G o R
  let T := ballV G o l
  constructor
  · intro x hx
    rw [deficit_is_links _ _ hx]
    by_cases hl : l ≤ R
    · have hc : (B.induce (T.toFinset : Set (Fin n))).Connected := by
        rw [Set.coe_toFinset]
        exact ball_connected G o hl
      have he := links_one h (block_disjoint B T hx) (block_connected B T x)
      have hb := connected_size hc
      change (links B T.toFinset (block B T x)).card + (inside B T.toFinset).card ≤ w+T.toFinset.card at he
      change (links B T.toFinset (block B T x)).card ≤ w+1
      omega
    have hempty : links B T.toFinset (block B T x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,hy,e⟩ := mem_links.mp hp
      have hh : p.2 ∈ T := le_trans (adj_keep.mp e).2.1 (ENat.natCast_le_natCast.mpr (by omega : R ≤ l))
      exact disjoint_left.mp (block_disjoint B T hx) (Set.mem_toFinset.mpr hh) hy
    change (links B T.toFinset (block B T x)).card ≤ _
    rw [hempty,card_empty]
    omega
  · intro U _ x hx
    rw [deficit_is_links _ _ hx,Set.ncard_eq_toFinset_card']
    have he := links_one h (block_disjoint B U hx) (block_connected B U x)
    exact (Nat.le_add_right _ _).trans he

private def bundleAt (G B : Net n) (T : Set (Fin n)) (x : Fin n) :=
  {e ∈ boundaryE G T | (outside B T).Reachable x e.2}

private lemma group_repr {G : Net n} {o : Fin n} {R l : ℕ}
    {S : Set (Fin n × Fin n)} (hs : S ∈ annulusGroups G o R l) :
    ∃ x, x ∉ ballV G o l ∧ S = bundleAt G (ballG G o R) (ballV G o l) x := by
  obtain ⟨e,he,rfl⟩ := hs
  exact ⟨e.2,he.2.2,rfl⟩

private lemma groups_disjoint {G B : Net n} {T : Set (Fin n)} {x y : Fin n}
    (h : bundleAt G B T x ≠ bundleAt G B T y) :
    Disjoint (block B T x) (block B T y) := by
  apply disjoint_left.mpr
  intro v hv hw
  have hxy := (in_block.mp hv).trans (in_block.mp hw).symm
  apply h
  ext e
  exact ⟨fun he => ⟨he.1,hxy.symm.trans he.2⟩,fun he => ⟨he.1,hxy.trans he.2⟩⟩

private lemma group_size (G : Net n) (o : Fin n) {R l : ℕ} (hl : l < R)
    {x : Fin n} (hx : x ∉ ballV G o l) :
    (bundleAt G (ballG G o R) (ballV G o l) x).ncard =
      (links (ballG G o R) (ballV G o l).toFinset (block (ballG G o R) (ballV G o l) x)).card := by
  rw [Set.ncard_eq_toFinset_card']
  apply congrArg Finset.card
  ext e
  rw [Set.mem_toFinset,mem_links,Set.mem_toFinset,in_block]
  constructor
  · rintro ⟨⟨had,ha,_⟩,hr⟩
    have h₁ : G.edist o e.1 ≤ l := ha
    have h₂ : G.edist o e.2 ≤ R := by
      calc
        _ ≤ G.edist o e.1 + G.edist e.1 e.2 := SimpleGraph.edist_triangle
        _ ≤ (l:ℕ∞)+1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr had]; gcongr
        _ ≤ _ := by exact_mod_cast hl
    exact ⟨ha,hr,adj_keep.mpr ⟨h₁.trans (ENat.natCast_le_natCast.mpr hl.le),h₂,had⟩⟩
  rintro ⟨ha,hr,hb⟩
  have hut : e.2 ∉ ballV G o l := fun h =>
    disjoint_left.mp (block_disjoint (ballG G o R) _ hx)
      (Set.mem_toFinset.mpr h) (in_block.mpr hr)
  exact ⟨⟨(adj_keep.mp hb).2.2,ha,hut⟩,hr⟩

private lemma groups_bound (G : Net n) (o : Fin n) {R l w : ℕ}
    (hf : fewCycles (ballG G o R) w) (hl : l < R)
    (I : Finset (Set (Fin n × Fin n))) (hi : ∀ S ∈ I, S ∈ annulusGroups G o R l) :
    (∑ S ∈ I, S.ncard) ≤ w + I.card := by
  let T := ballV G o l
  let B := ballG G o R
  let _ : Nonempty (Fin n) := ⟨o⟩
  have he (S : Set (Fin n × Fin n)) (hS : S ∈ I) :
      ∃ x, x ∉ T ∧ S = bundleAt G B T x := group_repr (hi _ hS)
  choose! f hf' using he
  let C (S : Set (Fin n × Fin n)) := block B T (f S)
  have ht : (B.induce (T.toFinset : Set (Fin n))).Connected := by
    rw [Set.coe_toFinset]
    exact ball_connected G o hl.le
  have hd (S : Set (Fin n × Fin n)) (hS : S ∈ I) : Disjoint T.toFinset (C S) :=
    block_disjoint B T (hf' S hS).1
  have hsep (S : Set (Fin n × Fin n)) (hS : S ∈ I)
      (U : Set (Fin n × Fin n)) (hU : U ∈ I) (hne : S ≠ U) : Disjoint (C S) (C U) := by
    apply groups_disjoint (G := G)
    exact fun h => hne ((hf' S hS).2.trans (h.trans (hf' U hU).2.symm))
  apply le_trans _ (links_total hf ht C I hd (fun S _ => block_connected _ _ _) hsep)
  apply sum_le_sum
  intro S hS
  calc
    _ = (bundleAt G B T (f S)).ncard := congrArg Set.ncard (hf' S hS).2
    _ ≤ _ := (group_size G o hl (hf' S hS).1).le

theorem prove_claim_9 : Audit.A7271.claim_9 := by
  intro n d w R l G o _ _ hf hl
  let A := annulusGroups G o R l
  let B := {S ∈ A | 1 < S.ncard}
  let I := B.toFinset
  have he : (∑ S ∈ I, S.ncard) ≤ w + I.card :=
    groups_bound G o hf hl I fun S h => (Set.mem_toFinset.mp h).1
  have h2 : 2 * I.card ≤ ∑ S ∈ I, S.ncard := by
    calc
      _ = ∑ _ ∈ I, (2:ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun S h => (Set.mem_toFinset.mp h).2
  have h3 : I.card ≤ w := by omega
  refine ⟨?_,?_,?_⟩
  · change B.ncard ≤ w
    rwa [Set.ncard_eq_toFinset_card']
  · have hsub : (⋃₀ B).toFinset ⊆ I.biUnion (fun S => S.toFinset) := by
      intro e h
      obtain ⟨S,hS,he⟩ := Set.mem_sUnion.mp (Set.mem_toFinset.mp h)
      exact mem_biUnion.mpr ⟨S,Set.mem_toFinset.mpr hS,Set.mem_toFinset.mpr he⟩
    change (⋃₀ B).ncard ≤ 2*w
    have hb := (card_le_card hsub).trans card_biUnion_le
    simp only [←Set.ncard_eq_toFinset_card'] at hb
    exact hb.trans (he.trans (by omega))
  · intro S hS
    simpa using groups_bound G o hf hl {S} (by simpa)

end Sub.S8254
