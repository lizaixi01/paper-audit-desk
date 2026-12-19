import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8504

open Audit.A4248

open Finset Classical

variable {n m l h : ℕ}

private def samples (n m : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard m

private lemma sample_count (n m : ℕ) : (samples n m).card = n.choose m := by
  simp [samples,card_powersetCard]

private lemma sample_around (A : Finset (Fin n)) (ha : A.card = l) (hm : l ≤ m) :
    ((samples n m).filter fun S => A ⊆ S).card = (n-l).choose (m-l) := by
  let W := (univ : Finset (Fin n)) \ A
  have hW : W.card = n-l := by
    rw [show W = _ from rfl, card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,ha]
  have hd {U : Finset (Fin n)} (hu : U ∈ W.powersetCard (m-l)) : Disjoint A U := by
    exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp ((mem_powersetCard.mp hu).1 hx')).2 hx
  calc
    _ = (W.powersetCard (m-l)).card := by
      symm
      apply card_bij (fun U _ => A ∪ U)
      · intro U hU
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,subset_union_left⟩
        rw [card_union_of_disjoint (hd hU),ha,(mem_powersetCard.mp hU).2,Nat.add_sub_of_le hm]
      · intro U hU V hV he
        rw [← union_sdiff_cancel_left (hd hU), ← union_sdiff_cancel_left (hd hV), he]
      intro S hS
      obtain ⟨h0,hsub⟩ := mem_filter.mp hS
      refine ⟨S \ A,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hsub⟩
      · exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
      rw [card_sdiff_of_subset hsub,ha,(mem_powersetCard.mp h0).2]
    _ = _ := by rw [card_powersetCard,hW]

private def loadOn {α : Type} (Y : Finset α) (s : α → Finset (Fin n)) (M : Finset (Fin n)) : ℝ :=
  ((Y.filter (fun y => s y ⊆ M)).card : ℝ)

private lemma uniform_load {α : Type} (Y : Finset α) (s : α → Finset (Fin n))
    (hs : ∀ y ∈ Y, (s y).card = l) (m : ℕ) :
    (∑ M ∈ samples n m, loadOn Y s M) * (n.choose l : ℝ) =
      (Y.card : ℝ) * (n.choose m : ℝ) * (m.choose l : ℝ) := by
  rcases le_or_gt l m with hm|hm
  · have htotal : (∑ M ∈ samples n m, loadOn Y s M) = (Y.card:ℝ) * (↑((n-l).choose (m-l)):ℝ) := by
      have hs' (M : Finset (Fin n)) :
          loadOn Y s M = ∑ y ∈ Y, if s y ⊆ M then (1:ℝ) else 0 := by
        rw [←sum_filter]
        simp [loadOn]
      simp_rw [hs']
      rw [sum_comm]
      calc
        _ = ∑ _ ∈ Y, (↑((n-l).choose (m-l)):ℝ) := by
          refine sum_congr rfl fun y hy => ?_
          rw [←sum_filter, sum_const,nsmul_eq_mul,mul_one,sample_around _ (hs y hy) hm]
        _ = _ := by simp
    rw [htotal,mul_assoc,mul_assoc (Y.card:ℝ),mul_comm (↑((n-l).choose (m-l)):ℝ)]
    exact congrArg ((Y.card:ℝ) * ·) (by exact_mod_cast (Nat.choose_mul (n := n) hm).symm)
  have hz (M : Finset (Fin n)) (hM : M ∈ samples n m) : loadOn Y s M = 0 := by
    have h0 : Y.filter (fun y => s y ⊆ M) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy',hsub⟩ := mem_filter.mp hy
      have hh := card_le_card hsub
      rw [hs y hy',(mem_powersetCard.mp hM).2] at hh
      exact hm.not_ge hh
    simp [loadOn,h0]
  rw [sum_eq_zero hz, Nat.choose_eq_zero_of_lt hm]
  simp

private noncomputable def rareRate (m h : ℕ) (δ : ℝ) : ℝ :=
  δ / ((2:ℝ)^h * h.factorial * ((m.choose h:ℝ) + 1))

private lemma rare_pos (m h : ℕ) {δ : ℝ} (hd : 0 < δ) : 0 < rareRate m h δ := by
  have hp : 0 < (h.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos h
  unfold rareRate
  positivity

private lemma scale_bound (hn : 2*h ≤ n) :
    (n:ℝ)^h ≤ (2:ℝ)^h * h.factorial * (n.choose h:ℝ) := by
  have hh : (n:ℝ) ≤ 2 * ((n+1-h:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n+1-h) by omega)
  calc
    _ ≤ (2 * ((n+1-h:ℕ):ℝ))^h := pow_le_pow_left₀ (Nat.cast_nonneg n) hh _
    _ = (2:ℝ)^h * (((n+1-h:ℕ):ℝ)^h) := mul_pow _ _ _
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm]
      exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos h : 0 < (h.factorial:ℝ))).mp
        (Nat.pow_le_choose h n)

private lemma rare_load {α : Type} (Y : Finset α) (s : α → Finset (Fin n))
    (hs : ∀ y ∈ Y, (s y).card = h) (m : ℕ) (hn : 2*h ≤ n)
    {δ : ℝ} (hd : 0 < δ) (hy : (Y.card:ℝ) ≤ rareRate m h δ * (n:ℝ)^h) :
    (∑ M ∈ samples n m, loadOn Y s M) ≤ δ * (n.choose m:ℝ) := by
  have hp := rare_pos m h hd
  have hh := hy.trans (mul_le_mul_of_nonneg_left (scale_bound hn) hp.le)
  have hx : rareRate m h δ * ((2:ℝ)^h * h.factorial) * (m.choose h:ℝ) ≤ δ := by
    have ht : 0 < (h.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [mul_assoc]
    unfold rareRate
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr
    linarith
  apply le_of_mul_le_mul_right _ (by exact_mod_cast Nat.choose_pos (show h ≤ n by omega) :
    0 < (n.choose h:ℝ))
  rw [uniform_load Y s hs]
  calc
    _ ≤ (rareRate m h δ * ((2:ℝ)^h * h.factorial * (n.choose h:ℝ))) * n.choose m *
        m.choose h := by gcongr
    _ = (rareRate m h δ * ((2:ℝ)^h * h.factorial) * m.choose h) * n.choose m *
        n.choose h := by ring
    _ ≤ _ := by gcongr

private noncomputable def occurrences (H : STEdges h)
    (P : (Fin h ↪ Fin n) → Prop) [DecidablePred P] : Finset (Finset (Fin n) × STEdges n) := by
  classical
  exact (univ.filter P).image (fun f => (univ.map f, stCopyEdges H f))

private lemma occurrence_size (H : STEdges h) (P : (Fin h ↪ Fin n) → Prop) [DecidablePred P] :
    ∀ t ∈ occurrences H P, t.1.card = h := by
  intro t ht
  obtain ⟨f,_,rfl⟩ := mem_image.mp ht
  simp

private lemma occurrence_inside (H : STEdges h) (P : (Fin h ↪ Fin n) → Prop) [DecidablePred P]
    (f : Fin m ↪ Fin n) (g : Fin h ↪ Fin m) (hg : P (g.trans f)) :
    1 ≤ loadOn (occurrences H P) Prod.fst (univ.map f) := by
  have hs : (univ.map (g.trans f)) ⊆ univ.map f := by
    rw [← Finset.map_map]
    exact map_subset_map.mpr (subset_univ _)
  have ht : ((univ.map (g.trans f)), stCopyEdges H (g.trans f)) ∈ occurrences H P :=
    mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
  unfold loadOn
  exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr ⟨_, mem_filter.mpr ⟨ht,hs⟩⟩))

private lemma get_part {A : Finset (Fin n)} (e : Fin m ↪ Fin n)
    (ha : A ⊆ univ.map e) : ∃ B : Finset (Fin m), B.map e = A := by
  refine ⟨univ.filter (fun a => e a ∈ A), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp ha).2
  intro hx
  obtain ⟨a,_,rfl⟩ := mem_map.mp (ha hx)
  exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

private def pulledEdges (e : Fin m ↪ Fin n) (C : STEdges n) : STEdges m :=
  univ.filter (fun a => a.map e ∈ C)

private lemma pulled_size (e : Fin m ↪ Fin n) (C : STEdges n) :
    loadOn C id (univ.map e) = ((pulledEdges e C).card : ℝ) := by
  unfold loadOn
  congr 1
  symm
  apply card_bij (fun a _ => a.map e)
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, map_subset_map.mpr (subset_univ a)⟩
  · exact fun _ _ _ _ he => map_injective e he
  intro a ha
  obtain ⟨b,hb⟩ := get_part e (A := a) (mem_filter.mp ha).2
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,hb.symm ▸ (mem_filter.mp ha).1⟩,hb⟩

private lemma pulled_uniform (e : Fin m ↪ Fin n) {C : STEdges n} (hc : stℓGraph l C) :
    stℓGraph l (pulledEdges e C) := by
  intro a ha
  simpa using hc _ (mem_filter.mp ha).2

private lemma pulled_copy (e : Fin m ↪ Fin n) {C : STEdges n} (H : STEdges h)
    (g : Fin h ↪ Fin m) (hsub : stCopyEdges H g ⊆ pulledEdges e C) :
    stCopyEdges H (g.trans e) ⊆ C := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  have ht : b.map g ∈ stCopyEdges H g := mem_map.mpr ⟨b,hb,rfl⟩
  have he : (b.map g).map e ∈ C := (mem_filter.mp (hsub ht)).2
  rw [map_map] at he
  exact he

private noncomputable def extremal (H : STEdges h) (m l : ℕ) : ℕ :=
  (((samples m l).powerset).filter (stHFree H)).sup Finset.card

private noncomputable def density (H : STEdges h) (l : ℕ) : ℝ :=
  sInf (Set.range (fun j : ℕ => (extremal H (j+l) l:ℝ) / (↑((j+l).choose l):ℝ)))

private lemma density_nonneg (H : STEdges h) (l : ℕ) : 0 ≤ density H l := by
  apply Real.sInf_nonneg
  rintro _ ⟨i,rfl⟩
  positivity

private lemma small_sample (H : STEdges h) {C : STEdges n} (hc : stℓGraph l C)
    (S : Finset (Fin n)) (hS : S.card = m) {a : ℝ} (ha : 0 ≤ a)
    (hh : (extremal H m l:ℝ) ≤ a * m.choose l) :
    loadOn C id S ≤ (a + loadOn (occurrences H (fun g => stCopyEdges H g ⊆ C))
      Prod.fst S) * m.choose l := by
  let f := (S.orderEmbOfFin hS).toEmbedding
  have hf : univ.map f = S := map_orderEmbOfFin_univ S hS
  let D := pulledEdges f C
  have he : loadOn C id S = (D.card : ℝ) := hf ▸ pulled_size f C
  rw [he]
  have hd : D ⊆ samples m l := fun b hb =>
    mem_powersetCard.mpr ⟨subset_univ _,pulled_uniform f hc b hb⟩
  by_cases hfree : stHFree H D
  · have hb : D.card ≤ extremal H m l :=
      le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hd,hfree⟩)
    refine le_trans ((show (D.card:ℝ) ≤ extremal H m l by exact_mod_cast hb).trans hh) ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)
  obtain ⟨g,hg⟩ := not_forall.mp hfree
  have hocc := occurrence_inside H (fun e => stCopyEdges H e ⊆ C) f g
    (pulled_copy f H g (not_not.mp hg))
  rw [hf] at hocc
  have hsize := card_le_card hd
  rw [sample_count] at hsize
  refine le_trans (show (D.card:ℝ) ≤ m.choose l by exact_mod_cast hsize) ?_
  exact le_mul_of_one_le_left (by positivity) (hocc.trans (le_add_of_nonneg_left ha))

private lemma super73 : claim_73 := by
  intro h l H _ _ ε hε
  have he : 0 < ε/2 := by positivity
  let D := density H l
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (fun j : ℕ => (extremal H (j+l) l:ℝ) / (↑((j+l).choose l):ℝ)))
    (show D < D + ε/2 by linarith)
  let m := j+l
  have hm : 0 < (m.choose l : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have hh : (extremal H m l:ℝ) ≤ (D+ε/2) * m.choose l := ((div_lt_iff₀ hm).mp hj).le
  refine ⟨max m (2*h), rareRate m h (ε/2), rare_pos m h he, ?_⟩
  intro n hn C hc hsmall
  let Y := occurrences H (fun g => stCopyEdges H g ⊆ C)
  have hw : (Y.card:ℝ) ≤ rareRate m h (ε/2) * (n:ℝ)^h := hsmall
  have hb := rare_load Y Prod.fst (occurrence_size _ _) m (le_of_max_le_right hn) he hw
  have hbound :
      (∑ S ∈ samples n m, loadOn C id S) ≤
        (D+ε) * (n.choose m:ℝ) * m.choose l := by
    calc
      _ ≤ ∑ S ∈ samples n m, ((D+ε/2) + loadOn Y Prod.fst S) * m.choose l := by
        refine sum_le_sum fun S hs => small_sample H hc S (mem_powersetCard.mp hs).2
          (add_nonneg (density_nonneg H l) he.le) hh
      _ = ((n.choose m:ℝ)*(D+ε/2) + ∑ S ∈ samples n m, loadOn Y Prod.fst S) * m.choose l := by
        rw [← Finset.sum_mul, sum_add_distrib,sum_const,nsmul_eq_mul,sample_count]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hb]) hm.le
  have hp : 0 < (n.choose m:ℝ) := by exact_mod_cast Nat.choose_pos (le_of_max_le_left hn)
  have htotal := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (α := ℝ) (n.choose l))
  rw [uniform_load C id hc] at htotal
  change (C.card:ℝ) ≤ (D+ε) * n.choose l
  apply le_of_mul_le_mul_right _ (mul_pos hp hm)
  linarith only [htotal]

variable {H : STEdges h} {r j : ℕ}

private abbrev Labels (h n : ℕ) := Fin h ↪ Fin n
private abbrev LabelSet (h n : ℕ) := Finset (Labels h n)
private abbrev Copies (n : ℕ) := Finset (STEdges n)

private noncomputable def complete (H : STEdges h) (n : ℕ) : Copies n :=
  univ.image (stCopyEdges H)

private noncomputable def chooseLabels (H : STEdges h) (G : Copies n) : LabelSet h n :=
  univ.filter (fun f => stCopyEdges H f ∈ G)

private def countLabels (H : STEdges h) (X : LabelSet h n) (S : STEdges n) : ℕ :=
  (X.filter fun f => stCopyEdges H f ⊆ S).card

private lemma label_count {α β : Type} [Fintype α] [Fintype β] :
    Fintype.card (α ↪ β) ≤ Fintype.card β ^ Fintype.card α := by
  classical
  rw [← Fintype.card_fun]
  exact Fintype.card_le_of_injective (fun f : α ↪ β => (f : α → β))
    (fun _ _ h => Function.Embedding.ext (congrFun h))

private lemma total_labels (X : LabelSet h n) : X.card ≤ n^h := by
  apply (card_le_univ _).trans
  simpa using (label_count (α := Fin h) (β := Fin n))

private noncomputable def fiberN (H : STEdges h) (S : STEdges n) :=
  (univ : LabelSet h n).filter (fun f => stCopyEdges H f = S)

private lemma permute_copy (H : STEdges h) (f : Labels h n) (q : Equiv.Perm (Fin n)) :
    stCopyEdges H (f.trans q.toEmbedding) =
      (stCopyEdges H f).map ⟨Finset.map q.toEmbedding,Finset.map_injective _⟩ := by
  unfold stCopyEdges
  rw [Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro S
  exact (Finset.map_map _ _ _).symm

private lemma fiber_mono {A B : STEdges n}
    (ha : A ∈ complete H n) (hb : B ∈ complete H n) :
    (fiberN H A).card ≤ (fiberN H B).card := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp ha
  obtain ⟨g,_,rfl⟩ := mem_image.mp hb
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  have he : f.trans q.toEmbedding = g := Function.Embedding.ext hq
  apply card_le_card_of_injOn (fun u : Labels h n => u.trans q.toEmbedding)
  · intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [permute_copy,(mem_filter.mp hu).2,← permute_copy,he]
  intro u _ v _ huv
  exact Function.Embedding.ext (fun i => q.injective (congrArg (fun f : Labels h n => f i) huv))

private lemma count_identity {G : Copies n} (S : STEdges n) :
    countLabels H (chooseLabels H G) S =
      ∑ A ∈ G.filter (fun A => A ⊆ S), (fiberN H A).card := by
  unfold countLabels chooseLabels fiberN
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp

private lemma fiber_prices {G : Copies n} (hg : G ⊆ complete H n)
    {ε : ℝ} (he : 0 < ε) (hn : 0 < n) (hG : ε*(n:ℝ)^h ≤ G.card)
    (S : STEdges n) :
    ((G.filter (fun A => A ⊆ S)).card:ℝ) ≤ countLabels H (chooseLabels H G) S ∧
    (countLabels H (chooseLabels H G) S : ℝ) ≤
      (1/ε)*((G.filter (fun A => A ⊆ S)).card:ℝ) := by
  have hbound (A) (hA : A ∈ G) : ((fiberN H A).card:ℝ) ≤ 1/ε := by
    have htot : G.card * (fiberN H A).card ≤ n^h := by
      have hsum := sum_le_sum (s := G) (fun B hB => fiber_mono (hg hA) (hg hB))
      rw [sum_const,smul_eq_mul] at hsum
      apply hsum.trans
      unfold fiberN
      rw [sum_card_fiberwise_eq_card_filter]
      exact total_labels _
    have ht : (G.card:ℝ)*(fiberN H A).card ≤ (n:ℝ)^h := by exact_mod_cast htot
    rw [le_div_iff₀ he]
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^h by positivity)
    linarith only [ht,mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg (α := ℝ) (fiberN H A).card)]
  rw [count_identity,Nat.cast_sum]
  constructor
  · apply le_trans (b := ∑ _A ∈ G.filter (fun A => A ⊆ S), (1:ℝ)) (by simp)
    refine sum_le_sum fun A hA => ?_
    obtain ⟨f,hf,heq⟩ := mem_image.mp (hg (mem_filter.mp hA).1)
    exact_mod_cast (show 1 ≤ (fiberN H A).card from card_pos.mpr
      ⟨f,mem_filter.mpr ⟨hf,heq⟩⟩)
  apply (sum_le_sum fun A hA => hbound A (mem_filter.mp hA).1).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

private def verts (S : STEdges n) := S.biUnion id

private lemma support_lt (hu : stℓGraph l H) (hh : 2 ≤ H.card) :
    l < (verts H).card := by
  obtain ⟨a,ha,b,hb,h⟩ := one_lt_card.mp hh
  have h1 : a ⊆ verts H := subset_biUnion_of_mem id ha
  have h2 : b ⊆ verts H := subset_biUnion_of_mem id hb
  by_contra! hle
  exact h ((eq_of_subset_of_card_le h1 (hle.trans (hu _ ha).ge)).trans
    (eq_of_subset_of_card_le h2 (hle.trans (hu _ hb).ge)).symm)

private lemma support_map (H : STEdges h) (f : Labels h n) :
    verts (stCopyEdges H f) = (verts H).map f := by
  ext i
  simp only [verts,mem_biUnion,id_eq,stCopyEdges,mem_map,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,hi⟩
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact ⟨j,⟨a,ha,hj⟩,rfl⟩
  rintro ⟨j,⟨a,ha,hj⟩,rfl⟩
  exact ⟨_,⟨a,ha,rfl⟩,mem_map.mpr ⟨j,hj,rfl⟩⟩

private lemma partial_copy {S : STEdges n} {f : Labels h n} (h : S ⊆ stCopyEdges H f) :
    ∃ P ⊆ H, S = stCopyEdges P f := by
  refine ⟨H.filter (fun U => U.map f ∈ S),filter_subset _ _,?_⟩
  ext U
  constructor
  · intro hu
    obtain ⟨B,hB,rfl⟩ := mem_map.mp (h hu)
    exact mem_map.mpr ⟨B,mem_filter.mpr ⟨hB,hu⟩,rfl⟩
  intro hu
  obtain ⟨B,hB,rfl⟩ := mem_map.mp hu
  exact (mem_filter.mp hB).2

private lemma fixed_positions (U : Finset (Fin n)) (d : U ↪ Fin h) :
    ((univ : LabelSet h n).filter (fun f => ∀ i, f (d i) = i.val)).card ≤
      n^(h-U.card) := by
  let T := (univ : Finset (Fin h)) \ univ.image d
  let S := (univ : LabelSet h n).filter (fun f => ∀ i, f (d i) = i.val)
  let a : S → T → Fin n := fun f i => f.val i.val
  have hi : Function.Injective a := by
    intro f g he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases hh : i ∈ univ.image d
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hh
      exact ((mem_filter.mp f.property).2 j).trans ((mem_filter.mp g.property).2 j).symm
    exact congrFun he ⟨i,mem_sdiff.mpr ⟨mem_univ _,hh⟩⟩
  have hT : T.card = h-U.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ d.injective,
      card_univ,card_univ,Fintype.card_coe,Fintype.card_fin]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hT] using
    Fintype.card_le_of_injective a hi

private lemma support_count (U : Finset (Fin n)) (hs : U.card ≤ h) (hp : 0 < h)
    (X : LabelSet h n) (hX : ∀ f ∈ X, U ⊆ univ.map f) :
    X.card ≤ h^h * n^(h-U.card) := by
  let D : Finset (U ↪ Fin h) := univ
  let A (d : U ↪ Fin h) := (univ : LabelSet h n).filter fun f => ∀ i, f (d i) = i.val
  have hu : X ⊆ D.biUnion A := by
    intro f hf
    choose g _ hg using fun i : U => mem_map.mp (hX f hf i.property)
    have hi : Function.Injective g := fun i j h => Subtype.ext
      ((hg i).symm.trans ((congrArg f h).trans (hg j)))
    exact mem_biUnion.mpr ⟨⟨g,hi⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  apply ((card_le_card hu).trans card_biUnion_le).trans
  apply (sum_le_sum (fun d _ => fixed_positions U d)).trans
  rw [sum_const,smul_eq_mul]
  have hd : D.card ≤ h^U.card := by
    simpa only [D,card_univ,Fintype.card_fin,Fintype.card_coe] using
      (label_count (α := U) (β := Fin h))
  exact Nat.mul_le_mul_right _ (hd.trans (Nat.pow_le_pow_right hp hs))

private noncomputable def mDens (H : STEdges h) (l : ℕ) : ℝ :=
  sSup ((fun S : STEdges h => (S.card - 1 : ℝ)/((verts S).card - l)) ''
    ((H.powerset.filter fun S => 1 < S.card) : Set (STEdges h)))

private lemma dens_lb {P : STEdges h} (hu : stℓGraph l H) (hp : P ⊆ H)
    (hp2 : 2 ≤ P.card) :
    0 < mDens H l ∧ ((P.card:ℝ)-1)/mDens H l ≤ (verts P).card-l := by
  let D := H.powerset.filter fun S => 1 < S.card
  let R := fun S : STEdges h => (S.card - 1 : ℝ)/((verts S).card-l)
  have h1 : R P ≤ mDens H l :=
    le_csSup (D.finite_toSet.image R).bddAbove
      ⟨P,mem_filter.mpr ⟨mem_powerset.mpr hp,hp2⟩,rfl⟩
  have h2 : 0 < (verts P).card-(l:ℝ) := sub_pos.mpr (by
    exact_mod_cast support_lt (H := P) (fun a ha => hu a (hp ha)) hp2)
  have h3 : 0 < (P.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp2)
  have h4 := (div_pos h3 h2).trans_le h1
  refine ⟨h4,(div_le_iff₀ h4).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ h2).mp h1

private lemma support_cost {q : ℝ} (hn : 1 ≤ n)
    (hu : stℓGraph l H) (hl : 0 < h)
    (hq : (n:ℝ)^(-1/mDens H l) ≤ q)
    (S : STEdges n) (hs : 2 ≤ S.card) :
    (n:ℝ)^l * (((univ : LabelSet h n).filter
      (fun f => S ⊆ stCopyEdges H f)).card:ℝ) ≤
       (h:ℝ)^h * (n:ℝ)^h * q^(S.card-1) := by
  let X := (univ : LabelSet h n).filter fun f => S ⊆ stCopyEdges H f
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hq0 := (Real.rpow_pos_of_pos hn0 _).trans_le hq
  by_cases hx : X.Nonempty
  · obtain ⟨f,hf⟩ := hx
    obtain ⟨P,hP,rfl⟩ := partial_copy (mem_filter.mp hf).2
    have he : (stCopyEdges P f).card = P.card := card_map _
    rw [he] at hs ⊢
    have hsub (g) (hg : g ∈ X) : verts (stCopyEdges P f) ⊆ univ.map g := by
      intro v hv
      obtain ⟨b,hb,hv'⟩ := mem_biUnion.mp hv
      obtain ⟨a,_,rfl⟩ := mem_map.mp ((mem_filter.mp hg).2 hb)
      exact (map_subset_map.mpr (subset_univ a)) hv'
    have hcard := (card_le_univ (verts P)).trans (Fintype.card_fin h).le
    have hv : (verts (stCopyEdges P f)).card = (verts P).card := by rw [support_map,card_map]
    have hbound := support_count _ (hv.trans_le hcard) hl X hsub
    rw [hv] at hbound
    have hb : (X.card:ℝ) ≤ (h:ℝ)^h * (n:ℝ)^(h-(verts P).card) := by exact_mod_cast hbound
    apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq
      (P.card-1)) (by positivity : (0:ℝ) ≤ (h:ℝ)^h*(n:ℝ)^h))
    rw [mul_left_comm,mul_assoc _ ((n:ℝ)^h)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← pow_add,← Real.rpow_mul_natCast hn0.le,← Real.rpow_natCast (n:ℝ) h,
      ← Real.rpow_add hn0,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    rw [Nat.cast_add,Nat.cast_sub hcard,Nat.cast_sub (by omega : 1 ≤ P.card),Nat.cast_one,
      show -1/mDens H l*((P.card:ℝ)-1) = -(((P.card:ℝ)-1)/mDens H l) by ring]
    linarith [(dens_lb hu hP hs).2]
  change (n:ℝ)^l * (X.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero,mul_zero]
  positivity

private abbrev Indexing (m n l : ℕ) := Fin m ≃ ↥(samples n l)

private def code (b : Indexing m n l) (S : STEdges n) : Finset (Fin m) :=
  univ.filter fun i => (b i).val ∈ S

private def readCode (b : Indexing m n l) (S : Finset (Fin m)) : STEdges n :=
  S.image fun i => (b i).val

private lemma read_size (b : Indexing m n l) (S : Finset (Fin m)) :
    (readCode b S).card = S.card :=
  card_image_of_injective _ (fun _ _ h => b.injective (Subtype.ext h))

private lemma read_uniform (b : Indexing m n l) (S : Finset (Fin m)) :
    stℓGraph l (readCode b S) := by
  intro E he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact (mem_powersetCard.mp (b i).property).2

private lemma code_read (b : Indexing m n l) (S : Finset (Fin m)) : code b (readCode b S) = S := by
  ext i
  simp only [code,mem_filter,mem_univ,true_and,readCode,mem_image]
  exact ⟨fun ⟨j,hj,h⟩ => (b.injective (Subtype.ext h)) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

private lemma read_code (b : Indexing m n l) {S : STEdges n} (hu : stℓGraph l S) :
    readCode b (code b S) = S := by
  ext E
  constructor
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hi).2
  intro he
  let x : samples n l := ⟨E,mem_powersetCard.mpr ⟨subset_univ _,hu E he⟩⟩
  exact mem_image.mpr ⟨b.symm x,mem_filter.mpr ⟨mem_univ _,by rwa [b.apply_symm_apply]⟩,
    by rw [b.apply_symm_apply]⟩

private lemma code_sub (b : Indexing m n l) {S T : STEdges n} (h : S ⊆ T) :
    code b S ⊆ code b T :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hx).2⟩

private lemma read_sub (b : Indexing m n l) {S T : Finset (Fin m)} (h : S ⊆ T) :
    readCode b S ⊆ readCode b T := image_mono _ h

private lemma copy_uniform (hu : stℓGraph l H) (f : Labels h n) :
    stℓGraph l (stCopyEdges H f) := by
  intro E he
  obtain ⟨e,hE,rfl⟩ := mem_map.mp he
  exact (card_map _).trans (hu _ hE)

private def imageGraph (b : Indexing m n l) (H : STEdges h) (X : LabelSet h n) :
    STGraph m := X.val.map (fun f => code b (stCopyEdges H f))

private lemma image_uniform (b : Indexing m n l) (hu : stℓGraph l H) (X : LabelSet h n) :
    stUniform H.card (imageGraph b H X) := by
  intro S hs
  obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp hs
  rw [← read_size b,read_code b (copy_uniform hu f)]
  exact card_map _

private lemma image_count (b : Indexing m n l) (hu : stℓGraph l H) (X : LabelSet h n)
    (U : Finset (Fin m)) :
    (stInduced (imageGraph b H X) U).card = countLabels H X (readCode b U) := by
  have he (f : Labels h n) : code b (stCopyEdges H f) ⊆ U ↔ stCopyEdges H f ⊆ readCode b U := by
    constructor
    · intro hs
      simpa only [read_code b (copy_uniform hu f)] using read_sub b hs
    intro hs
    simpa only [code_read] using code_sub b hs
  simp only [imageGraph,stInduced,Multiset.filter_map,Multiset.card_map,
    Function.comp_def,he,countLabels,Finset.filter_val,Finset.card_def]

private lemma image_degree (b : Indexing m n l) (hu : stℓGraph l H) (X : LabelSet h n)
    (S : Finset (Fin m)) :
    stDegree (imageGraph b H X) S ≤ ((univ : LabelSet h n).filter
      (fun f => readCode b S ⊆ stCopyEdges H f)).card := by
  unfold stDegree imageGraph
  rw [Multiset.filter_map,Multiset.card_map]
  apply card_le_card (s := X.filter (fun f => S ⊆ code b (stCopyEdges H f)))
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,by
    simpa only [read_code b (copy_uniform hu f)] using read_sub b (mem_filter.mp hf).2⟩

open Real

variable {G : STGraph n}

private lemma weight_sum (hu : stUniform r G) :
    ∑ i : Fin n, stDegree G {i} = r*G.card := by
  induction G using Multiset.induction_on with
  | empty => simp [stDegree]
  | cons e G ih =>
    have he := hu e (by simp)
    have hs := ih (fun f hf => hu f (by simp [hf]))
    have add (i : Fin n) :
        stDegree (e ::ₘ G) {i} = stDegree G {i} + if i ∈ e then 1 else 0 := by
      simp only [stDegree,Multiset.filter_cons,singleton_subset_iff]
      split <;> simp
    simp only [add,sum_add_distrib,hs,sum_boole,filter_mem_eq_inter,univ_inter,
      he,Multiset.card_cons,mul_add,mul_one,Nat.cast_id]

private lemma mass_iff (hu : stUniform r G) (hn : 0 < n) :
    n*stAverageDegree G = (r:ℝ)*G.card := by
  rw [stAverageDegree,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact_mod_cast weight_sum hu

private lemma codecrease (U : Finset (Fin n)) (i : Fin n) (j : ℕ) :
    stMaximumDegree (stInduced G U) i j ≤ stMaximumDegree G i j := by
  apply Finset.sup_le
  intro S hS
  apply le_trans _ (Finset.le_sup (f := stDegree G) hS)
  unfold stDegree stInduced
  apply Multiset.card_le_card
  exact Multiset.filter_le_filter _ (Multiset.filter_le _ _)

private noncomputable def codeSum (r : ℕ) :=
  (2:ℝ)^(stTriangular r-1) *
    ∑ j ∈ range (r-1), (2:ℝ)^(-stTriangular (j+1))

private noncomputable def slack (r : ℕ) : ℝ := 1/(12*(r.factorial:ℝ))
private noncomputable def ratio (r : ℕ) : ℝ := 1-1/(2*(r.factorial:ℝ))
private noncomputable def scale (r : ℕ) : ℝ := 2/(slack r)^2
private noncomputable def expense (r : ℕ) (τ : ℝ) : ℝ :=
  r*(scale r*τ)*(1+log (1/(scale r*τ)))

private lemma step_params (r : ℕ) : 0 < slack r ∧ 1 ≤ scale r ∧ 0 ≤ ratio r ∧ ratio r < 1 := by
  have hf : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hs : 0 < slack r := by unfold slack; positivity
  have h1 : slack r ≤ 1 := by unfold slack; rw [div_le_one (by positivity)]; linarith
  refine ⟨hs,?_,?_,?_⟩
  · rw [scale,le_div_iff₀ (by positivity)]
    nlinarith
  · unfold ratio
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith
  exact sub_lt_self _ (by positivity)

private lemma expense_nonneg {τ : ℝ} (ht : 0 < τ) (hs : scale r*τ ≤ 1) :
    0 ≤ expense r τ := by
  have h1 := (step_params r).2.1
  have hlog := log_nonneg ((le_div_iff₀ (by positivity)).mpr (by simpa using hs :
    1*(scale r*τ) ≤ 1))
  unfold expense
  positivity

private lemma induced_codegree {β q L : ℝ} (b : Indexing m n l)
    (hu : stℓGraph l H) (hr : 2 ≤ H.card) (hn : 1 ≤ n)
    (hβ : 0 < β) (hq : (n:ℝ)^(-1/mDens H l) ≤ q) (hl : 1 ≤ L)
    (X : LabelSet h n) (U : Finset (Fin m))
    (hU : β*(n:ℝ)^h < ((stInduced (imageGraph b H X) U).card:ℝ)) (hm : 0 < m) :
    stCodegree H.card (stInduced (imageGraph b H X) U) (L*q) ≤
      codeSum H.card * ((h:ℝ)^h / (L*β)) := by
  let J := imageGraph b H X
  let P := stInduced J U
  let r := H.card
  have hu' : stUniform r P := fun S hs => image_uniform b hu X _ (Multiset.mem_filter.mp hs).1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' := (Real.rpow_pos_of_pos hn' _).trans_le hq
  have hl' : 0 < L := by linarith
  have hp : 0 < h := lt_of_le_of_lt (Nat.zero_le l) (support_lt hu hr) |>.trans_le
    ((card_le_univ _).trans (Fintype.card_fin h).le)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by unfold r; omega)
  have hP : β*(n:ℝ)^h ≤ (r:ℝ)*P.card :=
    hU.le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hr1)
  have hP0 := (show 0 < β*(n:ℝ)^h by positivity).trans_le hP
  have hm' : (m:ℝ) ≤ (n:ℝ)^l := by
    have ha := Fintype.card_congr b
    rw [Fintype.card_fin,Fintype.card_coe,sample_count] at ha
    exact_mod_cast (ha.le.trans (Nat.choose_le_pow n l))
  have hterm (j : ℕ) (hj : 2 ≤ j) :
      stCodegreeTerm P (L*q) j ≤ (h:ℝ)^h/(L*β) := by
    let K := (h:ℝ)^h*(n:ℝ)^h*q^(j-1)
    have hv (v : Fin m) : (m:ℝ)*(stMaximumDegree P v j:ℝ) ≤ K := by
      have h' : (stMaximumDegree P v j:ℝ) ≤ K/m := by
        have hh : 0 ≤ K/m := by unfold K; positivity
        apply (Nat.le_floor_iff hh).mp
        apply Finset.sup_le
        intro S hs
        have he := (mem_powersetCard.mp (mem_filter.mp hs).1).2
        have he' : (readCode b S).card = j := (read_size b S).trans he
        have hcost := support_cost hn hu hp hq (readCode b S) (by omega)
        rw [he'] at hcost
        rw [Nat.le_floor_iff hh,le_div_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
        have hdeg : stDegree P S ≤ stDegree J S := by
          unfold stDegree
          exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.filter_le _ _))
        exact (mul_le_mul hm' (Nat.cast_le.mpr (hdeg.trans (image_degree b hu X _)))
          (Nat.cast_nonneg _) (by positivity)).trans hcost
      rw [mul_comm]
      exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp h'
    have hsum : ∑ v, (stMaximumDegree P v j:ℝ) ≤ K := by
      have h' := sum_le_sum (s := univ) (fun v _ => hv v)
      rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h'
      exact le_of_mul_le_mul_left h' (Nat.cast_pos.mpr hm)
    unfold stCodegreeTerm
    rw [mass_iff hu' hm]
    apply (div_le_iff₀ (mul_pos (by positivity) hP0)).mpr
    apply hsum.trans
    have hp' : L ≤ L^(j-1) := (pow_one L).symm.le.trans (pow_le_pow_right₀ hl (by omega))
    rw [mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right hp' (pow_pos hq' (j-1)).le) hP
      (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ (h:ℝ)^h/(L*β)))
    exact le_of_eq (by unfold K;field_simp)
  unfold stCodegree codeSum
  rw [mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm (j+2) (by omega)) (by positivity)

private lemma induced_sub {U S : Finset (Fin n)} (G : STGraph n) (hs : S ⊆ U) :
    stInduced (stInduced G U) S = stInduced G S := by
  have h (e : Finset (Fin n)) : e ⊆ S ∧ e ⊆ U ↔ e ⊆ S :=
    and_iff_left_of_imp fun he => he.trans hs
  simp only [stInduced,Multiset.filter_filter,h]

private lemma next_cover (base : claim_39) (hn : 0 < n) (hr : 2 ≤ r) (hu : stUniform r G)
    {U : Finset (Fin n)} (hh : 0 < (stInduced G U).card)
    {τ M : ℝ} (hM : M ≤ (stInduced G U).card) (ht : 0 < τ) (hτ : τ ≤ (slack r)^2/r)
    (hd : stCodegree r (stInduced G U) τ ≤ slack r) :
    ∃ F : Finset (Finset (Fin n)), ∃ B : (Fin r → Finset (Fin n)) → Finset (Fin n),
      (∀ I ⊆ U, ((stInduced G I).card:ℝ) ≤ 2*r*τ^r*M/slack r →
        ∃ T : Fin r → Finset (Fin n), (∀ i, T i ⊆ I) ∧ (↑(∑ i, (T i).card) : ℝ) ≤ r*(scale r*τ)*n ∧
          I ⊆ B T ∧ B T ∈ F) ∧
      (∀ S ∈ F, ((stInduced G S).card:ℝ) ≤ ratio r*(stInduced G U).card) ∧
      (F.card:ℝ) ≤ exp (expense r τ*n) := by
  let H := stInduced G U
  have hu' : stUniform r H := fun e he => hu e (Multiset.mem_filter.mp he).1
  have hs := (step_params r).1
  have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (0:ℝ) < r := by linarith
  have hscale : scale r*τ ≤ 1 := by
    rw [scale,div_mul_eq_mul_div,div_le_one (by positivity)]
    nlinarith [(le_div_iff₀ hr').mp hτ]
  have hscale0 : 0 < scale r := by unfold scale; positivity
  obtain ⟨C,hC,_⟩ := base n r hn hr H hh hu' τ (slack r) ht hs hd
  let K := smallFamilies r n ((r:ℝ)*(scale r*τ)*n)
  let A := K.filter (fun T => stDegreeMeasure H (C T) ≤ ratio r)
  refine ⟨A.image (fun T => U ∩ C T),(fun T => U ∩ C T),?_,?_,?_⟩
  · intro I hi hind
    have hi' : ((stInduced H I).card:ℝ) ≤ 2*r*τ^r*H.card/slack r := by
      rw [show stInduced H I = _ from induced_sub G hi]
      exact hind.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM
        (by positivity)) hs.le)
    obtain ⟨T,hT,hsub,_,hp,hq⟩ := hC I (Or.inr (Or.inr hi'))
    have hk : T ∈ K := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [Nat.cast_sum]
      apply (sum_le_sum (fun i _ => hp i)).trans
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,scale]
      exact le_of_eq (by ring)
    have hcost : stDegreeMeasure H (C T) ≤ ratio r := by
      have h' : 2*r*τ/slack r ≤ 2*slack r := by
        rw [div_le_iff₀ hs]; linarith [(le_div_iff₀ hr').mp hτ]
      apply hq.trans
      have he : 1-1/(r.factorial:ℝ)+4*slack r+2*slack r = ratio r := by
        unfold slack ratio
        ring
      linarith only [h',he]
    exact ⟨T,hT,(mem_filter.mp hk).2,subset_inter hi hsub,
      mem_image_of_mem _ (mem_filter.mpr ⟨hk,hcost⟩)⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    have he : stInduced G (U ∩ C T) = stInduced H (C T) := by
      simp only [H,stInduced,Multiset.filter_filter,subset_inter_iff,and_comm]
    rw [he]
    obtain ⟨h1,h2,h3⟩ := prove_claim_36 n r hn (by omega) H hh hu' (C T)
    exact ((h1.trans h2.le).trans h3.le).trans
      (mul_le_mul_of_nonneg_right (mem_filter.mp hT).2 (Nat.cast_nonneg _))
  apply (Nat.cast_le.mpr (card_image_le.trans (show A.card ≤ K.card from card_filter_le _ _))).trans
  apply (prove_claim_59 r n (scale r*τ) (mul_pos hscale0 ht).le hscale).trans
  exact le_of_eq (congrArg exp (by unfold expense; ring))

private abbrev Record (n : ℕ) := List (Finset (Fin n))

private lemma iterate_cover (base : claim_39) (hn : 0 < n) (hr : 2 ≤ r) (hu : stUniform r G)
    {τ M : ℝ} (ht : 0 < τ) (hτ : τ ≤ (slack r)^2/r)
    (hx : 0 ≤ expense r τ) (hM : 0 < M)
    (hd : ∀ U, M < (stInduced G U).card → stCodegree r (stInduced G U) τ ≤ slack r)
    (z : ℕ) (U : Finset (Fin n)) (hstep : (ratio r)^z*((stInduced G U).card:ℝ) ≤ M) :
    ∃ B : Finset (Finset (Fin n)), ∃ C : Record n → Finset (Fin n),
      (∀ I ⊆ U, ((stInduced G I).card:ℝ) ≤ 2*r*τ^r*M/slack r →
        ∃ T : Record n, (∀ S ∈ T, S ⊆ I) ∧ T.length ≤ z*r ∧
          ((T.map Finset.card).sum:ℝ) ≤ z*(r*(scale r*τ)*n) ∧ I ⊆ C T ∧ C T ∈ B) ∧
      (∀ S ∈ B, ((stInduced G S).card:ℝ) ≤ M) ∧
      (B.card:ℝ) ≤ exp (z * (expense r τ*n)) := by
  have hs : 0 < scale r := lt_of_lt_of_le zero_lt_one (step_params r).2.1
  induction z generalizing U with
  | zero =>
    rw [pow_zero,one_mul] at hstep
    refine ⟨{U},fun _ => U,fun _ hi _ => ⟨[],by simp [hi]⟩,?_,by simp⟩
    exact fun S h => (mem_singleton.mp h).symm ▸ hstep
  | succ z ih =>
    by_cases h : ((stInduced G U).card:ℝ) ≤ M
    · refine ⟨{U},fun _ => U,fun _ hi _ => ⟨[],?_,?_,?_,hi,mem_singleton_self _⟩,
        fun S hS => (mem_singleton.mp hS).symm ▸ h,?_⟩
      · simp
      · simp
      · rw [List.map_nil,List.sum_nil,Nat.cast_zero]; positivity
      rw [card_singleton,Nat.cast_one,Real.one_le_exp_iff]
      positivity
    have hp := lt_of_not_ge h
    obtain ⟨A,P,hA,hc,ha⟩ := next_cover base hn hr hu (Nat.cast_pos.mp (hM.trans hp))
      hp.le ht hτ (hd _ hp)
    have hsmall (a : A) : (ratio r)^z*((stInduced G a.val).card:ℝ) ≤ M := by
      rw [pow_succ,mul_assoc] at hstep
      exact (mul_le_mul_of_nonneg_left (hc _ a.property)
        (pow_nonneg (step_params r).2.2.1 z)).trans hstep
    choose B C hB hS hb using fun a : A => ih _ (hsmall a)
    let head : Record n → Fin r → Finset (Fin n) :=
      fun L => Function.invFun List.ofFn (L.take r)
    let D := fun L : Record n =>
      if h : P (head L) ∈ A then C ⟨P (head L),h⟩ (L.drop r) else ∅
    refine ⟨univ.biUnion B,D,?_,?_,?_⟩
    · intro I hi hind
      obtain ⟨T,hT,hsize,hti,htA⟩ := hA I hi hind
      let a : A := ⟨P T,htA⟩
      obtain ⟨L,hL,hl,hcost,hsub,hCL⟩ := hB a I hti hind
      have heq : D (List.ofFn T ++ L) = C a L := by
        have he : head (List.ofFn T ++ L) = T := by
          unfold head
          rw [List.take_left' List.length_ofFn]
          exact Function.leftInverse_invFun List.ofFn_injective T
        unfold D
        simp only [he,dite_eq_left htA,List.drop_left' List.length_ofFn]
        rfl
      refine ⟨List.ofFn T ++ L,?_,?_,?_,?_⟩
      · intro S hS'
        rcases List.mem_append.mp hS' with h | h
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
          exact hT i
        exact hL S h
      · rw [List.length_append,List.length_ofFn,Nat.succ_mul]
        omega
      · rw [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Nat.cast_add,
          Nat.cast_succ]
        simp only [Function.comp_apply]
        linarith only [hsize,hcost]
      rw [heq]
      exact ⟨hsub,mem_biUnion.mpr ⟨a,mem_univ _,hCL⟩⟩
    · intro S h'
      obtain ⟨a,_,hB'⟩ := mem_biUnion.mp h'
      exact hS a S hB'
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun a _ => hb a)).trans
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,Nat.cast_succ,
      add_comm (z:ℝ),add_mul,one_mul,exp_add]
    exact mul_le_mul_of_nonneg_right ha (exp_pos _).le

private lemma big_factor (r h : ℕ) (hr : 2 ≤ r) {β ε : ℝ}
    (hβ : 0 < β) (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ codeSum r * ((h:ℝ)^h/(L*β)) ≤ slack r ∧
      1/ε ≤ 2*r*L^r*β/slack r := by
  let x := codeSum r*(h:ℝ)^h/(slack r*β)
  let y := slack r/(2*r*β*ε)
  let L := max 1 (max x y)
  have h1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := by linarith
  have hs := (step_params r).1
  have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨L,h1,?_,?_⟩
  · have hx : x ≤ L := (le_max_left x y).trans (le_max_right _ _)
    unfold x at hx
    field_simp at hx ⊢
    linarith
  have hy : y ≤ L^r := ((le_max_right x y).trans (le_max_right 1 _)).trans
    ((pow_one L).symm.le.trans (pow_le_pow_right₀ h1 (by omega)))
  unfold y at hy
  field_simp at hy ⊢
  linarith

private lemma coding_cost {q L a c : ℝ} (ha : 0 < a) (hn : (3:ℝ) ≤ n)
    (hm : m ≤ n^l) (hL : 1 ≤ L) (hq : (n:ℝ)^(-a) ≤ q)
    {z : ℕ} (hb : z*(r:ℝ)*scale r*L*(1+a) ≤ c) :
    z* (expense r (L*q)*m) ≤ c*q*(n:ℝ)^l*log n := by
  have hd : 0 < (n:ℝ) := by linarith
  have hlog : 1 ≤ log n := (le_log_iff_exp_le hd).mpr (by linarith [Real.exp_one_lt_d9])
  have hs := (step_params r).2.1
  have hq' := (rpow_pos_of_pos hd _).trans_le hq
  have h1 : 1+log (1/(scale r*(L*q))) ≤ (1+a)*log n := by
    have hx : (n:ℝ)^(-a) ≤ scale r*(L*q) :=
      hq.trans ((le_mul_of_one_le_left hq'.le hL).trans
        (le_mul_of_one_le_left (by positivity) hs))
    have hu := log_le_log (rpow_pos_of_pos hd _) hx
    rw [log_rpow hd] at hu
    rw [one_div,log_inv]
    linarith
  have hm' : (m:ℝ) ≤ (n:ℝ)^l := by exact_mod_cast hm
  calc
    _ = (z*(r:ℝ)*scale r*L*q*m)*(1+log (1/(scale r*(L*q)))) := by unfold expense; ring
    _ ≤ (z*(r:ℝ)*scale r*L*q*(n:ℝ)^l)*((1+a)*log n) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity))
          (by have : 0 ≤ log n := by linarith
              positivity))
    _ = z*(r:ℝ)*scale r*L*(1+a)*q*(n:ℝ)^l*log n := by ring
    _ ≤ _ := by gcongr

private def costed (I : STEdges n) (c q : ℝ) (l : ℕ) (B : Copies n)
    (C : List (STEdges n) → STEdges n) : Prop :=
  ∃ T : List (STEdges n), (∀ S ∈ T, S ⊆ I) ∧ (T.length:ℝ) ≤ c ∧
    ((T.map Finset.card).sum:ℝ) ≤ c*q*(n:ℝ)^l ∧ I ⊆ C T ∧ C T ∈ B

private lemma record_under (b : Indexing m n l) {I : STEdges n} (hi : stℓGraph l I)
    {B : Finset (Finset (Fin m))} {C : Record m → Finset (Fin m)}
    {T : Record m} (ht : ∀ S ∈ T, S ⊆ code b I)
    (hs : code b I ⊆ C T) (hf : C T ∈ B) {c q : ℝ}
    (h1 : (T.length:ℝ) ≤ c) (h2 : ((T.map Finset.card).sum:ℝ) ≤ c*q*(n:ℝ)^l) :
    costed I c q l (B.image (readCode b)) (fun L => readCode b (C (L.map (code b)))) := by
  refine ⟨T.map (readCode b),?_,by rwa [List.length_map],?_,?_⟩
  · intro S hS
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hS
    simpa only [read_code b hi] using read_sub b (ht A hA)
  · simpa only [List.map_map,Function.comp_def,read_size] using h2
  have h : (T.map (readCode b)).map (code b) = T := by
    simp only [List.map_map,Function.comp_def,code_read,List.map_id_fun',id_eq]
  simp only [h]
  exact ⟨by simpa only [read_code b hi] using read_sub b hs,mem_image_of_mem _ hf⟩

private lemma unroll (base : claim_39) (b : Indexing m n l) (hu : stℓGraph l H)
    (hr : 2 ≤ H.card) (hm : 0 < m) (hn : (3:ℝ) ≤ n)
    (X : LabelSet h n) {q L β ε c : ℝ}
    (hq : (n:ℝ)^(-1/mDens H l) ≤ q) (hl : 1 ≤ L)
    (hβ : 0 < β)
    (hf : codeSum H.card * ((h:ℝ)^h/(L*β)) ≤ slack H.card)
    (he : 1/ε ≤ 2*H.card*L^H.card*β/slack H.card)
    (hτ : L*q ≤ (slack H.card)^2/H.card)
    {z : ℕ} (hz : ratio H.card^z < β)
    (hc : (↑(z*H.card:ℕ):ℝ) ≤ c)
    (hc' : z*(H.card:ℝ)*scale H.card*L ≤ c)
    (hc'' : z*(H.card:ℝ)*scale H.card*L*(1+1/mDens H l) ≤ c) :
    ∃ B : Copies n, ∃ C : List (STEdges n) → STEdges n,
      (∀ S ∈ B, stℓGraph l S ∧ (countLabels H X S:ℝ) ≤ β*(n:ℝ)^h) ∧
      (B.card:ℝ) ≤ exp (c*q*(n:ℝ)^l*log n) ∧
      ∀ I, stℓGraph l I → (countLabels H X I:ℝ) ≤ 1/ε*(q^H.card*(n:ℝ)^h) →
        costed I c q l B C := by
  let J := imageGraph b H X
  let M := β*(n:ℝ)^h
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn' : 1 ≤ n := Nat.cast_pos.mp hn0
  have hq' := (Real.rpow_pos_of_pos hn0 _).trans_le hq
  have ht : 0 < L*q := by positivity
  have hu' := image_uniform b hu X
  have hd (U : Finset (Fin m)) (h : M < (stInduced J U).card) :
      stCodegree H.card (stInduced J U) (L*q) ≤ slack H.card :=
    (induced_codegree b hu hr hn' hβ hq hl X U h hm).trans hf
  have hscale : scale H.card*(L*q) ≤ 1 := by
    have h2 : (2:ℝ) ≤ H.card := by exact_mod_cast hr
    have := (step_params H.card).1
    rw [scale,div_mul_eq_mul_div,div_le_one (by positivity)]
    nlinarith [(le_div_iff₀ (by linarith : (0:ℝ) < H.card)).mp hτ]
  have hstart : ratio H.card^z*((stInduced J univ).card:ℝ) ≤ M := by
    have hs : (X.card:ℝ) ≤ (n:ℝ)^h := by exact_mod_cast total_labels X
    rw [show stInduced J univ = J by simp [stInduced],
      show J.card = X.card from Multiset.card_map _ _]
    exact mul_le_mul hz.le hs (Nat.cast_nonneg _) hβ.le
  obtain ⟨F,C,hcov,hbound,hsize⟩ := iterate_cover base hm hr hu' ht hτ
    (expense_nonneg ht hscale) (show 0 < M by unfold M;positivity) hd z univ hstart
  have hnL : m ≤ n^l := by
    have he := Fintype.card_congr b
    rw [Fintype.card_fin,Fintype.card_coe,sample_count] at he
    exact he.le.trans (Nat.choose_le_pow _ _)
  refine ⟨F.image (readCode b),fun T => readCode b (C (T.map (code b))),?_,?_,?_⟩
  · intro S hS
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hS
    exact ⟨read_uniform b D,by rw [← image_count b hu X]; exact hbound D hD⟩
  · have hden := (dens_lb hu (Subset.rfl) hr).1
    have hq'' : (n:ℝ)^(-(1/mDens H l)) ≤ q := by rwa [← neg_div]
    exact ((Nat.cast_le.mpr card_image_le).trans hsize).trans
      (Real.exp_le_exp.mpr (coding_cost (by positivity) hn hnL hl hq'' hc''))
  intro I hi hI
  have hsmall : ((stInduced J (code b I)).card:ℝ) ≤
      2*H.card*(L*q)^H.card*M/slack H.card := by
    rw [show J = _ from rfl,image_count b hu,read_code b hi]
    apply (hI.trans (mul_le_mul_of_nonneg_right he (by positivity))).trans
    unfold M
    rw [mul_pow]
    exact le_of_eq (by ring)
  obtain ⟨T,hT,hlen,hcost,hsub,hmem⟩ := hcov _ (subset_univ _) hsmall
  apply record_under b hi hT hsub hmem ((Nat.cast_le.mpr hlen).trans hc)
  have ha := (step_params H.card).2.1
  have hc0 : 0 ≤ c := le_trans (Nat.cast_nonneg _) hc
  apply hcost.trans
  calc
    _ = z*(H.card:ℝ)*scale H.card*L*q*m := by ring
    _ ≤ c*q*(n:ℝ)^l := mul_le_mul (mul_le_mul_of_nonneg_right hc' hq'.le)
      (by exact_mod_cast hnL) (Nat.cast_nonneg _) (by positivity)

private lemma count_dominates (H : STEdges h) (S : STEdges n) :
    (occurrences H (fun g => stCopyEdges H g ⊆ S)).card ≤ countLabels H univ S :=
  Finset.card_image_le

private lemma label_cover (base : claim_39) (hu : stℓGraph l H) (hr : 2 ≤ H.card)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ n →
      ∀ q : ℝ, (n:ℝ)^(-1/mDens H l) ≤ q → q ≤ 1/c → ∀ X : LabelSet h n,
      ∃ B : Copies n, ∃ C : List (STEdges n) → STEdges n,
      (∀ S ∈ B, stℓGraph l S ∧ (countLabels H X S:ℝ) ≤ ε*(n:ℝ)^h ∧
        (X = univ → (S.card:ℝ) ≤ (density H l+ε)*(n.choose l:ℝ))) ∧
      (B.card:ℝ) ≤ exp (c*q*(n:ℝ)^l*log n) ∧
      ∀ I, stℓGraph l I → (countLabels H X I:ℝ) ≤ 1/ε*(q^H.card*(n:ℝ)^h) →
        costed I c q l B C := by
  let r := H.card
  have h2 : (2:ℝ) ≤ H.card := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by unfold r; linarith
  obtain ⟨n₀,η,hη,hforce⟩ := super73 h l H hu (by omega) ε he
  let β := min ε η
  have hβ : 0 < β := lt_min he hη
  obtain ⟨L,hL,hf,hcost⟩ := big_factor H.card h hr hβ he
  obtain ⟨z,hz⟩ := exists_pow_lt_of_lt_one hβ (step_params H.card).2.2.2
  have ha : ∀ᶠ c : ℝ in Filter.atTop, 3 ≤ c ∧ (h:ℝ) ≤ c ∧ (n₀:ℝ) ≤ c ∧
      L*r/(slack r)^2 ≤ c ∧ (↑(z*r:ℕ):ℝ) ≤ c ∧
      z*(r:ℝ)*scale r*L ≤ c ∧ z*(r:ℝ)*scale r*L*(1+1/mDens H l) ≤ c := by
    simp only [Filter.eventually_and]
    exact ⟨Filter.eventually_ge_atTop _,Filter.eventually_ge_atTop _,Filter.eventually_ge_atTop _,
      Filter.eventually_ge_atTop _,Filter.eventually_ge_atTop _,Filter.eventually_ge_atTop _,
      Filter.eventually_ge_atTop _⟩
  obtain ⟨c,hc,hch,hcn,hcl,hc0,hc1,hc2⟩ := ha.exists
  have hc' : 0 < c := by linarith
  refine ⟨c,hc',?_⟩
  intro n hn q hq hq' X
  have hl : l ≤ n := (support_lt hu hr).le.trans
    (((card_le_univ _).trans (Fintype.card_fin h).le).trans (Nat.cast_le.mp (hch.trans hn)))
  let m := (samples n l).card
  let b : Indexing m n l := (Fintype.equivFinOfCardEq (Fintype.card_coe (samples n l))).symm
  have hm : 0 < m := by unfold m;rw [sample_count]; exact Nat.choose_pos hl
  have hτ : L*q ≤ (slack H.card)^2/H.card := by
    have hs := (step_params r).1
    have hr' := (div_le_iff₀ (pow_pos hs 2)).mp hcl
    apply (mul_le_mul_of_nonneg_left hq' (by linarith : 0 ≤ L)).trans
    change L*(1/c) ≤ (slack r)^2/r
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hc' hr0]
    linarith
  obtain ⟨B,C,hS,hB,hT⟩ := unroll base b hu hr hm (hc.trans hn) X hq hL hβ hf hcost hτ
    hz hc0 hc1 hc2
  refine ⟨B,C,?_,hB,hT⟩
  intro S h
  obtain ⟨hu',hs⟩ := hS S h
  refine ⟨hu',hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)),?_⟩
  rintro rfl
  apply hforce n (Nat.cast_le.mp (hcn.trans hn)) S hu'
  exact (Nat.cast_le.mpr (count_dominates H S)).trans
    (hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))

private lemma dense_version (base : claim_39) : claim_71 := by
  intro h l H hu hr ε he
  obtain ⟨c,hc,hbound⟩ := label_cover base hu hr he
  refine ⟨c,hc,?_⟩
  intro n hn G hG hd q hq hq'
  have hn' : 0 < n := Nat.cast_pos.mp (hc.trans_le hn)
  have hsub : G ⊆ complete H n := hG
  obtain ⟨B,C,hB,hnum,hcov⟩ := hbound n hn q hq hq' (chooseLabels H G)
  refine ⟨B,C,?_,hnum,?_⟩
  · intro S hs
    obtain ⟨hg,hx,hv⟩ := hB S hs
    refine ⟨hg,(fiber_prices hsub he hn' hd S).1.trans hx,?_⟩
    intro h
    apply hv
    apply eq_univ_of_forall
    intro f
    exact mem_filter.mpr ⟨mem_univ _,h.symm ▸ (show stCopyEdges H f ∈ complete H n from
      mem_image_of_mem _ (mem_univ _))⟩
  intro I hi hI
  exact hcov I hi ((fiber_prices hsub he hn' hd I).2.trans
    (mul_le_mul_of_nonneg_left hI.le (by positivity)))

private lemma all_version (base : claim_39) : claim_4 := by
  intro h l H hu hr ε he
  obtain ⟨c,hc,hbound⟩ := label_cover base hu hr he
  have hm := (dens_lb hu (Subset.rfl) hr).1
  let a := 1/mDens H l
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨D,hD⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds (by positivity : (0:ℝ)<1/c)))
  let c' := max c (max D 1)
  have hc' : c ≤ c' := le_max_left _ _
  refine ⟨c',hc.trans_le hc',?_⟩
  intro n hn
  have h1 := le_of_max_le_left hn
  have h2 := le_of_max_le_left (le_of_max_le_right hn)
  have hn1 : (1:ℝ) ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hn0 : 0 < (n:ℝ) := by linarith
  let q := (n:ℝ)^(-a)
  have hq : (n:ℝ)^(-1/mDens H l) ≤ q := by unfold q a;rw [neg_div]
  have hp : 0 < q := by unfold q;positivity
  obtain ⟨B,C,hB,hnum,hcov⟩ := hbound n h1 q hq (hD _ h2).le univ
  have hx : c*q*(n:ℝ)^l ≤ c'*(n:ℝ)^((l:ℝ)-1/mDens H l) := by
    rw [Real.rpow_sub hn0,Real.rpow_natCast]
    unfold q
    rw [Real.rpow_neg hn0.le]
    change _ ≤ c'*((n:ℝ)^l/(n:ℝ)^a)
    have heq : c*((n:ℝ)^a)⁻¹*(n:ℝ)^l = c*((n:ℝ)^l/(n:ℝ)^a) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  refine ⟨B,C,?_,hnum.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hx (log_nonneg hn1))),?_⟩
  · intro S hs
    obtain ⟨hS,hx',hcard⟩ := hB S hs
    exact ⟨hS,(Nat.cast_le.mpr (count_dominates H S)).trans hx',hcard rfl⟩
  intro I hi hf
  have h0 : countLabels H univ I = 0 := by
    unfold countLabels
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun f h => hf f (mem_filter.mp h).2
  obtain ⟨T,hT,hl,hs,hI,hCt⟩ := hcov I hi (by rw [h0];positivity)
  exact ⟨T,hT,hl.trans hc',hs.trans hx,hI,hCt⟩

theorem prove_claim_4 : Audit.A4248.claim_4 := all_version Audit.A4248.prove_claim_39

theorem prove_claim_71 : Audit.A4248.claim_71 := dense_version Audit.A4248.prove_claim_39

end Sub.S8504
