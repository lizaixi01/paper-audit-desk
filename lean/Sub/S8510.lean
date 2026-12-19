import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8510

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

private def sendEdge (e : Fin m ↪ Fin n) (a : STEdgeType m l) : STEdgeType n l :=
  ⟨a.val.map e, by rw [card_map,a.property]⟩

private def preColor (e : Fin m ↪ Fin n) (R : Finset (STEdgeType n l)) :=
  univ.filter (fun a : STEdgeType m l => sendEdge e a ∈ R)

private lemma pre_mem (e : Fin m ↪ Fin n) (R : Finset (STEdgeType n l)) (a : STEdgeType m l) :
    a ∈ preColor e R ↔ sendEdge e a ∈ R := by simp [preColor]

private def preTemplate (e : Fin m ↪ Fin n) (C : STTemplate n l) : STTemplate m l :=
  ⟨preColor e C.red, preColor e C.blue⟩

private lemma pre_entire (e : Fin m ↪ Fin n) {C : STTemplate n l} (he : C.red ∪ C.blue = univ) :
    (preTemplate e C).red ∪ (preTemplate e C).blue = univ := by
  ext a
  have hm : sendEdge e a ∈ C.red ∪ C.blue := by rw [he]; exact mem_univ _
  simpa [preTemplate, pre_mem] using hm

private def colorCopy (H : STEdges h) (C : STTemplate n l) (f : Fin h ↪ Fin n) :=
  ∀ a : STEdgeType h l,
    (a.val ∈ H → sendEdge f a ∈ C.red) ∧ (a.val ∉ H → sendEdge f a ∈ C.blue)

private lemma pre_copy (H : STEdges h) (C : STTemplate n l)
    (e : Fin m ↪ Fin n) (g : Fin h ↪ Fin m) (hg : colorCopy H (preTemplate e C) g) :
    colorCopy H C (g.trans e) := by
  intro a
  have he : sendEdge (g.trans e) a = sendEdge e (sendEdge g a) :=
    Subtype.ext (Finset.map_map _ _ _).symm
  rw [he]
  exact ⟨fun ha => (pre_mem _ _ _).mp ((hg a).1 ha),
    fun ha => (pre_mem _ _ _).mp ((hg a).2 ha)⟩

private lemma pre_card (e : Fin m ↪ Fin n) (R B : Finset (STEdgeType n l)) :
    loadOn (R \ B) Subtype.val (univ.map e) =
      ((preColor e R \ preColor e B).card : ℝ) := by
  unfold loadOn
  congr 1
  symm
  refine card_bij (fun a _ => sendEdge e a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
    refine mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨(pre_mem _ _ _).mp h1, mt (pre_mem _ _ _).mpr h2⟩,?_⟩
    exact map_subset_map.mpr (subset_univ _)
  · intro a _ b _ hab
    exact Subtype.ext (map_injective e (congrArg (fun a : STEdgeType n l => a.val) hab))
  intro b hb
  obtain ⟨hmem,hsub⟩ := mem_filter.mp hb
  obtain ⟨a,ha⟩ := get_part e (A := b.val) hsub
  let w : STEdgeType m l := ⟨a, by rw [← card_map e, ha, b.property]⟩
  have hbw : sendEdge e w = b := Subtype.ext ha
  refine ⟨w,?_,hbw⟩
  simpa only [mem_sdiff,pre_mem,hbw] using hmem

private noncomputable def price (C : STTemplate n l) (p : ℝ) :=
  -((C.red \ C.blue).card : ℝ) * Real.logb 2 p -
    ((C.blue \ C.red).card : ℝ) * Real.logb 2 (1-p)

private noncomputable def restrictedPrice (C : STTemplate n l) (p : ℝ) (S : Finset (Fin n)) :=
  -loadOn (C.red \ C.blue) Subtype.val S * Real.logb 2 p -
    loadOn (C.blue \ C.red) Subtype.val S * Real.logb 2 (1-p)

private lemma price_nonneg (C : STTemplate n l) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    0 ≤ price C p := by
  have h1 := Real.logb_nonpos (by norm_num : (1:ℝ) < 2) hp.le hp'.le
  have h2 := Real.logb_nonpos (by norm_num : (1:ℝ) < 2)
    (sub_nonneg.mpr hp'.le) (sub_le_self 1 hp.le)
  exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h2)
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _)) h1))

private lemma sum_prices (C : STTemplate n l) (p : ℝ) (m : ℕ) :
    (∑ S ∈ samples n m, restrictedPrice C p S) * (n.choose l : ℝ) =
      price C p * n.choose m * m.choose l := by
  have hm (Y : Finset (STEdgeType n l)) :=
    uniform_load Y Subtype.val (l := l) (fun i _ => i.property) m
  simp only [restrictedPrice, price, sum_sub_distrib, ← Finset.sum_mul, sum_neg_distrib]
  linear_combination - Real.logb 2 p * hm (C.red \ C.blue) -
    Real.logb 2 (1-p) * hm (C.blue \ C.red)

private noncomputable def bestPrice (H : STEdges h) (m l : ℕ) (p : ℝ) :=
  sInf {x : ℝ | ∃ C : STTemplate m l, C.red ∪ C.blue = univ ∧
    (∀ f : Fin h ↪ Fin m, ¬colorCopy H C f) ∧ x = price C p}

private noncomputable def colorLimit (H : STEdges h) (l : ℕ) (p : ℝ) :=
  sSup (Set.range (fun j : ℕ => bestPrice H (j+l) l p / (↑((j+l).choose l) : ℝ)))

private lemma price_lower (H : STEdges h) (C : STTemplate n l) (he : C.red ∪ C.blue = univ)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (S : Finset (Fin n)) (hS : S.card = m) {a : ℝ} (ha : 0 < a)
    (hh : a * m.choose l ≤ bestPrice H m l p) :
    (a - a * loadOn (occurrences H (colorCopy H C)) Prod.fst S) * m.choose l ≤
      restrictedPrice C p S := by
  let f := (S.orderEmbOfFin hS).toEmbedding
  let D := preTemplate f C
  have hf : univ.map f = S := map_orderEmbOfFin_univ S hS
  have hv : restrictedPrice C p S = price D p := by
    unfold restrictedPrice
    rw [← hf, pre_card, pre_card]
    rfl
  rw [hv]
  by_cases hfree : ∀ g : Fin h ↪ Fin m, ¬colorCopy H D g
  · have hb : bestPrice H m l p ≤ price D p := by
      apply csInf_le _ (show price D p ∈ {x | ∃ C' : STTemplate m l,
        C'.red ∪ C'.blue = univ ∧ (∀ g : Fin h ↪ Fin m, ¬colorCopy H C' g) ∧ x = price C' p}
        from ⟨D,pre_entire f he,hfree,rfl⟩)
      refine ⟨0, ?_⟩
      rintro _ ⟨C',_,_,rfl⟩
      exact price_nonneg C' hp hp'
    refine le_trans ?_ (hh.trans hb)
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (mul_nonneg ha.le (Nat.cast_nonneg _))) (by positivity)
  obtain ⟨g,hg⟩ := not_forall.mp hfree
  have hocc := occurrence_inside H (colorCopy H C) f g (pre_copy H C f g (not_not.mp hg))
  rw [hf] at hocc
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_mul_of_one_le_right ha.le hocc)) (by positivity)) (price_nonneg D hp hp')

private lemma super74 : claim_74 := by
  intro h l _ H _ ε p hε _ hp hp'
  let D := colorLimit H l p
  rcases le_or_gt D ε with hlo|hhi
  · refine ⟨0,1,by norm_num,fun N _ C _ _ => ?_⟩
    change (D-ε)*(N.choose l : ℝ) ≤ price C p
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) (by positivity))
      (price_nonneg C hp hp')
  let a := D - ε/2
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (fun j : ℕ => bestPrice H (j+l) l p / (↑((j+l).choose l):ℝ)))
    (show a < D by unfold a; linarith)
  let m := j+l
  have hm : 0 < (m.choose l:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have hh : a * m.choose l ≤ bestPrice H m l p := ((lt_div_iff₀ hm).mp hj).le
  let δ := (ε/2)/a
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨max m (2*h),rareRate m h δ,rare_pos m h hδ,?_⟩
  intro n hn C hc hc'
  let Y := occurrences H (colorCopy H C)
  have hw : (Y.card:ℝ) ≤ rareRate m h δ * (n:ℝ)^h := hc'
  have hb := rare_load Y Prod.fst (occurrence_size _ _) m (le_of_max_le_right hn) hδ hw
  have hpen : a * (∑ S ∈ samples n m, loadOn Y Prod.fst S) ≤ ε/2 * n.choose m := by
    have hw' := mul_le_mul_of_nonneg_left hb ha.le
    rw [←mul_assoc,show a * δ = ε/2 from mul_div_cancel₀ _ ha.ne'] at hw'
    exact hw'
  have hbnd : (D-ε) * (n.choose m:ℝ) * m.choose l ≤
      ∑ S ∈ samples n m, restrictedPrice C p S := by
    calc
      _ ≤ ((n.choose m:ℝ) * a - a * ∑ S ∈ samples n m, loadOn Y Prod.fst S) * m.choose l := by
        apply mul_le_mul_of_nonneg_right _ hm.le
        dsimp [a] at hpen ⊢
        linarith only [hpen]
      _ = ∑ S ∈ samples n m, (a - a * loadOn Y Prod.fst S) * m.choose l := by
        rw [← Finset.sum_mul, sum_sub_distrib, ← Finset.mul_sum, sum_const,nsmul_eq_mul,sample_count]
      _ ≤ _ := sum_le_sum fun S hS =>
        price_lower H C hc hp hp' S (mem_powersetCard.mp hS).2 ha hh
  have hm' : 0 < (n.choose m:ℝ) := by exact_mod_cast Nat.choose_pos (le_of_max_le_left hn)
  have ht := mul_le_mul_of_nonneg_right hbnd (Nat.cast_nonneg (α := ℝ) (n.choose l))
  rw [sum_prices] at ht
  change (D-ε) * n.choose l ≤ price C p
  apply le_of_mul_le_mul_right _ (mul_pos hm' hm)
  linarith only [ht]

variable {H : STEdges h} {r j : ℕ}

private abbrev Labels (h n : ℕ) := Fin h ↪ Fin n
private abbrev LabelSet (h n : ℕ) := Finset (Labels h n)
private lemma label_count {α β : Type} [Fintype α] [Fintype β] :
    Fintype.card (α ↪ β) ≤ Fintype.card β ^ Fintype.card α := by
  classical
  rw [← Fintype.card_fun]
  exact Fintype.card_le_of_injective (fun f : α ↪ β => (f : α → β))
    (fun _ _ h => Function.Embedding.ext (congrFun h))

private lemma total_labels (X : LabelSet h n) : X.card ≤ n^h := by
  apply (card_le_univ _).trans
  simpa using (label_count (α := Fin h) (β := Fin n))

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

private lemma next_cover (base : claim_39) (hn : 0 < n) (hr : 2 ≤ r) (hu : stUniform r G)
    {U : Finset (Fin n)} (hh : 0 < (stInduced G U).card)
    {τ : ℝ} (ht : 0 < τ) (hτ : τ ≤ (slack r)^2/r)
    (hd : stCodegree r (stInduced G U) τ ≤ slack r) :
    ∃ F : Finset (Finset (Fin n)),
      (∀ I ⊆ U, stIndependent G I → ∃ S ∈ F, I ⊆ S) ∧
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
  refine ⟨A.image (fun T => U ∩ C T),?_,?_,?_⟩
  · intro I hi hind
    have hi' : stIndependent H I := fun e he => hind e (Multiset.mem_filter.mp he).1
    obtain ⟨T,_,hsub,_,hp,hq⟩ := hC I (Or.inl hi')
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
    exact ⟨U ∩ C T,mem_image_of_mem _ (mem_filter.mpr ⟨hk,hcost⟩),subset_inter hi hsub⟩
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

private lemma iterate_cover (base : claim_39) (hn : 0 < n) (hr : 2 ≤ r) (hu : stUniform r G)
    {τ γ : ℝ} (ht : 0 < τ) (hτ : τ ≤ (slack r)^2/r)
    (hx : 0 ≤ expense r τ) (hγ : 0 < γ)
    (hd : ∀ U, γ < (stInduced G U).card →
      stCodegree r (stInduced G U) τ ≤ slack r)
    (z : ℕ) (U : Finset (Fin n))
    (hstep : (ratio r)^z*((stInduced G U).card:ℝ) ≤ γ) :
    ∃ B : Finset (Finset (Fin n)),
      (∀ I ⊆ U, stIndependent G I → ∃ S ∈ B, I ⊆ S) ∧
      (∀ S ∈ B, ((stInduced G S).card:ℝ) ≤ γ) ∧
      (B.card:ℝ) ≤ exp (z * (expense r τ*n)) := by
  induction z generalizing U with
  | zero =>
    rw [pow_zero,one_mul] at hstep
    exact ⟨{U},fun _ hi _ => ⟨U,mem_singleton_self _,hi⟩,
      fun S hs => (mem_singleton.mp hs).symm ▸ hstep,by simp⟩
  | succ z ih =>
    by_cases h : ((stInduced G U).card:ℝ) ≤ γ
    · refine ⟨{U},fun _ hi _ => ⟨U,mem_singleton_self _,hi⟩,
        fun S hs => (mem_singleton.mp hs).symm ▸ h,?_⟩
      rw [card_singleton,Nat.cast_one,Real.one_le_exp_iff]
      positivity
    have hp := lt_of_not_ge h
    have hh := Nat.cast_pos.mp (hγ.trans hp)
    obtain ⟨A,hA,hc,ha⟩ := next_cover base hn hr hu hh ht hτ (hd _ hp)
    have hsmall (a : A) : (ratio r)^z*((stInduced G a.val).card:ℝ) ≤ γ := by
      rw [pow_succ,mul_assoc] at hstep
      exact (mul_le_mul_of_nonneg_left (hc _ a.property)
        (pow_nonneg (step_params r).2.2.1 z)).trans hstep
    choose B hB hs hb using fun a : A => ih _ (hsmall a)
    refine ⟨univ.biUnion B,?_,?_,?_⟩
    · intro I hi hind
      obtain ⟨a,ha',hia⟩ := hA I hi hind
      obtain ⟨S,hS,hsub⟩ := hB ⟨a,ha'⟩ I hia hind
      exact ⟨S,mem_biUnion.mpr ⟨_,mem_univ _,hS⟩,hsub⟩
    · intro S hS
      obtain ⟨a,_,h'⟩ := mem_biUnion.mp hS
      exact hs a S h'
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun a _ => hb a)).trans
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,Nat.cast_succ,
      add_comm (z:ℝ),add_mul,one_mul,exp_add]
    exact mul_le_mul_of_nonneg_right ha (exp_pos _).le

private abbrev Ix (m n l : ℕ) := (STEdgeType n l × Bool) ≃ Fin m

private lemma edge_univ (n l : ℕ) : Fintype.card (STEdgeType n l) = n.choose l := by
  let f : STEdgeType n l ≃ samples n l :=
    Equiv.subtypeEquivRight (fun a => by simp [samples,mem_powersetCard])
  rw [Fintype.card_congr f,Fintype.card_coe,sample_count]

private def template (b : Ix m n l) (S : Finset (Fin m)) : STTemplate n l :=
  ⟨univ.filter (fun e => b (e,true) ∈ S),univ.filter (fun e => b (e,false) ∈ S)⟩

private def painted (I : STEdges n) (l : ℕ) : STTemplate n l :=
  ⟨univ.filter (fun e => e.val ∈ I),univ.filter (fun e => e.val ∉ I)⟩

private def block (b : Ix m n l) (H : STEdges h) (f : Labels h n) : Finset (Fin m) :=
  univ.image (fun e : STEdgeType h l => b (sendEdge f e,decide (e.val ∈ H)))

private def full (b : Ix m n l) (I : STEdges n) : Finset (Fin m) :=
  univ.image (fun e : STEdgeType n l => b (e,decide (e.val ∈ I)))

private def containsI (C : STTemplate n l) (I : STEdges n) :=
  ∀ e : STEdgeType n l, (e.val ∈ I → e ∈ C.red) ∧ (e.val ∉ I → e ∈ C.blue)

private lemma contains_of_sub (b : Ix m n l) {I : STEdges n} {S : Finset (Fin m)}
    (h : full b I ⊆ S) : containsI (template b S) I := by
  intro e
  have h' := h (mem_image_of_mem _ (mem_univ e))
  by_cases he : e.val ∈ I <;> simp [template,he] at h' ⊢ <;> assumption

private lemma copy_sub (b : Ix m n l) {S : Finset (Fin m)} {f : Labels h n}
    (hc : colorCopy H (template b S) f) : block b H f ⊆ S := by
  intro x hx
  obtain ⟨e,_,rfl⟩ := mem_image.mp hx
  by_cases he : e.val ∈ H
  · simpa only [decide_eq_true he] using (mem_filter.mp ((hc e).1 he)).2
  simpa only [decide_eq_false he] using (mem_filter.mp ((hc e).2 he)).2

private noncomputable def patternGraph (b : Ix m n l) (H : STEdges h) : STGraph m :=
  (univ : LabelSet h n).val.map (block b H)

private lemma pattern_uniform (b : Ix m n l) (H : STEdges h) :
    stUniform (h.choose l) (patternGraph b H) := by
  intro S hs
  obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp hs
  unfold block
  rw [card_image_of_injective,card_univ,edge_univ]
  intro e e' hh
  apply Subtype.ext
  apply map_injective f
  exact congrArg (fun p : STEdgeType n l × Bool => p.1.val) (b.injective hh)

private lemma pattern_free (b : Ix m n l) (I : STEdges n)
    (hI : ∀ f, ¬colorCopy H (painted I l) f) :
    stIndependent (patternGraph b H) (full b I) := by
  intro S hs hsub
  obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp hs
  apply hI f
  intro e
  obtain ⟨j,_,he⟩ := mem_image.mp (hsub (mem_image_of_mem _ (mem_univ e)))
  have h' := b.injective he
  have hj : j = sendEdge f e := congrArg Prod.fst h'
  have hx : decide (j.val ∈ I) = decide (e.val ∈ H) := congrArg Prod.snd h'
  subst j
  by_cases hm : e.val ∈ H <;> simp [painted,hm] at hx ⊢ <;> assumption

private lemma pattern_count (b : Ix m n l) (H : STEdges h) (S : Finset (Fin m)) :
    (occurrences H (colorCopy H (template b S))).card ≤
      (stInduced (patternGraph b H) S).card := by
  unfold occurrences stInduced patternGraph
  rw [Multiset.filter_map,Multiset.card_map]
  apply card_image_le.trans
  apply card_le_card (t := (univ : LabelSet h n).filter fun f => block b H f ⊆ S)
  exact fun _ h => mem_filter.mpr ⟨mem_univ _,copy_sub b (mem_filter.mp h).2⟩

private def project (b : Ix m n l) (i : Fin m) := (b.symm i).1.val

private lemma proj_inj (b : Ix m n l) (H : STEdges h) (f : Labels h n) :
    Set.InjOn (project b) (block b H f : Set (Fin m)) := by
  intro x hx y hy he
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  simp only [project,Equiv.symm_apply_apply,sendEdge] at he
  rw [show i = j from Subtype.ext (map_injective f he)]

private lemma edge_bound {q : ℝ} (hn : 1 ≤ n) (hl : 0 < l) (hh : l < h)
    (b : Ix m n l) (H : STEdges h) (hq : (n:ℝ)^(-1/mDens (samples h l) l) ≤ q)
    (S : Finset (Fin m)) (hs : 2 ≤ S.card) :
    (m:ℝ)*stDegree (patternGraph b H) S ≤
      2*(h:ℝ)^h*(n:ℝ)^h*q^(S.card-1) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq0 := (rpow_pos_of_pos hn0 _).trans_le hq
  let D := (univ : LabelSet h n).filter fun f => S ⊆ block b H f
  have he : stDegree (patternGraph b H) S = D.card := by
    unfold stDegree patternGraph
    rw [Multiset.filter_map,Multiset.card_map]
    rfl
  rw [he]
  by_cases hD : D.Nonempty
  · obtain ⟨f,hf⟩ := hD
    let T := S.image (project b)
    have hT : T.card = S.card :=
      card_image_of_injOn ((proj_inj b H f).mono (mem_filter.mp hf).2)
    have hU : stℓGraph l (samples h l) := fun _ h => (mem_powersetCard.mp h).2
    have hcost := support_cost hn hU (by omega) hq T (by omega)
    rw [hT] at hcost
    have hsub : D ⊆ (univ : LabelSet h n).filter (fun g => T ⊆ stCopyEdges (samples h l) g) := by
      intro g hg
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro e he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      obtain ⟨a,_,rfl⟩ := mem_image.mp ((mem_filter.mp hg).2 hi)
      refine mem_map.mpr ⟨a.val,mem_powersetCard.mpr ⟨subset_univ _,a.property⟩,?_⟩
      simp [project,sendEdge]
    have hm : (m:ℝ) ≤ 2*(n:ℝ)^l := by
      have hm' := Fintype.card_congr b
      rw [Fintype.card_prod,edge_univ,Fintype.card_bool,Fintype.card_fin] at hm'
      exact_mod_cast (hm'.ge.trans (by
        rw [mul_comm]
        exact Nat.mul_le_mul_left 2 (Nat.choose_le_pow n l)))
    apply (mul_le_mul hm (Nat.cast_le.mpr (card_le_card hsub))
      (Nat.cast_nonneg _) (by positivity)).trans
    linarith only [hcost]
  rw [not_nonempty_iff_eq_empty.mp hD,card_empty,Nat.cast_zero,mul_zero]
  positivity

private lemma induced_codegree {β q L : ℝ} (b : Ix m n l)
    (hl0 : 0 < l) (hh0 : l < h) (hr : 2 ≤ (h.choose l)) (hn : 1 ≤ n)
    (hβ : 0 < β) (hq : (n:ℝ)^(-1/mDens (samples h l) l) ≤ q) (hl : 1 ≤ L)
    (U : Finset (Fin m))
    (hU : β*(n:ℝ)^h < ((stInduced (patternGraph b H) U).card:ℝ)) (hm : 0 < m) :
    stCodegree (h.choose l) (stInduced (patternGraph b H) U) (L*q) ≤
      codeSum (h.choose l) * ((2*(h:ℝ)^h) / (L*β)) := by
  let J := patternGraph b H
  let P := stInduced J U
  let r := (h.choose l)
  have hu' : stUniform r P := fun S hs => pattern_uniform b H _ (Multiset.mem_filter.mp hs).1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' := (Real.rpow_pos_of_pos hn' _).trans_le hq
  have hl' : 0 < L := by linarith
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by unfold r; omega)
  have hP : β*(n:ℝ)^h ≤ (r:ℝ)*P.card :=
    hU.le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hr1)
  have hP0 := (show 0 < β*(n:ℝ)^h by positivity).trans_le hP
  have hterm (j : ℕ) (hj : 2 ≤ j) :
      stCodegreeTerm P (L*q) j ≤ (2*(h:ℝ)^h)/(L*β) := by
    let K := (2*(h:ℝ)^h)*(n:ℝ)^h*q^(j-1)
    have hv (v : Fin m) : (m:ℝ)*(stMaximumDegree P v j:ℝ) ≤ K := by
      have h' : (stMaximumDegree P v j:ℝ) ≤ K/m := by
        have hh : 0 ≤ K/m := by unfold K; positivity
        apply (Nat.le_floor_iff hh).mp
        apply Finset.sup_le
        intro S hs
        have he := (mem_powersetCard.mp (mem_filter.mp hs).1).2
        have hcost := edge_bound hn hl0 hh0 b H hq S (by omega)
        rw [he] at hcost
        rw [Nat.le_floor_iff hh,le_div_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
        have hdeg : stDegree P S ≤ stDegree J S := by
          unfold stDegree
          exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.filter_le _ _))
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) (Nat.cast_nonneg _)).trans hcost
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
      (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ (2*(h:ℝ)^h)/(L*β)))
    exact le_of_eq (by unfold K;field_simp)
  unfold stCodegree codeSum
  rw [mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm (j+2) (by omega)) (by positivity)

private lemma coding_cost {q L a c : ℝ} (ha : 0 < a) (hn : (3:ℝ) ≤ n)
    (hm : m ≤ 2*n^l) (hL : 1 ≤ L) (hq : (n:ℝ)^(-a) ≤ q)
    {z : ℕ} (hb : 2*z*(r:ℝ)*scale r*L*(1+a) ≤ c) :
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
  have hm' : (m:ℝ) ≤ 2*(n:ℝ)^l := by exact_mod_cast hm
  calc
    _ = (z*(r:ℝ)*scale r*L*q*m)*(1+log (1/(scale r*(L*q)))) := by unfold expense; ring
    _ ≤ (z*(r:ℝ)*scale r*L*q*(2*(n:ℝ)^l))*((1+a)*log n) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity))
          (by have : 0 ≤ log n := by linarith
              positivity))
    _ = 2*z*(r:ℝ)*scale r*L*(1+a)*q*(n:ℝ)^l*log n := by ring
    _ ≤ _ := by gcongr

private lemma valid_rank (hr : 2 ≤ h.choose l) : 0 < l ∧ l < h := by
  constructor
  · by_contra! hh
    rw [show l = 0 by omega,Nat.choose_zero_right] at hr
    omega
  by_contra! hh
  have := Nat.choose_le_choose l hh
  rw [Nat.choose_self] at this
  omega

private lemma template_thm (base : claim_39) : claim_10 := by
  intro h l H _hu hr ε he
  let r := h.choose l
  obtain ⟨hl0,hh⟩ := valid_rank hr
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r from hr)
  have hr0 : (0:ℝ) < r := by linarith
  let a := ((h:ℝ)-l)/((r:ℝ)-1)
  have ha : 0 < a := div_pos (sub_pos.mpr (by exact_mod_cast hh)) (by linarith)
  have hs := (step_params r).1
  let L := max 1 (codeSum r*(2*(h:ℝ)^h)/(slack r*ε))
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 0 < L := by linarith
  have hcost : codeSum r*(2*(h:ℝ)^h/(L*ε)) ≤ slack r := by
    have h : codeSum r*(2*(h:ℝ)^h)/(slack r*ε) ≤ L := le_max_right _ _
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity)).mp h]
  obtain ⟨z,hz⟩ := exists_pow_lt_of_lt_one he (step_params r).2.2.2
  let c := max 1 (2*z*r*scale r*L*(1+a))
  obtain ⟨D,hD⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_neg_atTop ha).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < (slack r)^2/r/L)))
  refine ⟨c,lt_of_lt_of_le zero_lt_one (le_max_left _ _),max 3 (max l ⌈D⌉₊),?_⟩
  intro n hn
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hln : l ≤ n := by omega
  have hnD : D ≤ (n:ℝ) := (Nat.le_ceil D).trans (Nat.cast_le.mpr (by omega))
  let q := (n:ℝ)^(-a)
  have hq0 : 0 < q := by unfold q; positivity
  have hq : (n:ℝ)^(-1/mDens (samples h l) l) ≤ q := by
    have h' : (mDens (samples h l) l)⁻¹ = a := prove_claim_11 h l hl0 hh
    rw [neg_div,one_div,h']
  have hτ : L*q ≤ (slack r)^2/r := by
    rw [mul_comm]
    exact (le_div_iff₀ hL').mp (hD _ hnD).le
  let m := Fintype.card (STEdgeType n l × Bool)
  let b := Fintype.equivFin (STEdgeType n l × Bool)
  have hm : m = n.choose l*2 := by unfold m; rw [Fintype.card_prod,edge_univ,Fintype.card_bool]
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos (Nat.choose_pos hln) (by decide)
  let J := patternGraph b H
  let M := ε*(n:ℝ)^h
  have hscale : scale r*(L*q) ≤ 1 := by
    rw [scale,div_mul_eq_mul_div,div_le_one (by positivity)]
    nlinarith [(le_div_iff₀ hr0).mp hτ]
  have hmass : ratio r^z*((stInduced J univ).card:ℝ) ≤ M := by
    have hsize : J.card ≤ n^h := by
      unfold J patternGraph
      rw [Multiset.card_map]
      exact total_labels univ
    rw [show stInduced J univ = J by simp [stInduced]]
    exact mul_le_mul hz.le (by exact_mod_cast hsize) (Nat.cast_nonneg _) he.le
  have hc (U : Finset (Fin m)) (hU : M < (stInduced J U).card) :
      stCodegree r (stInduced J U) (L*q) ≤ slack r :=
    (induced_codegree b hl0 hh hr (by omega) he hq hL U hU hm0).trans hcost
  have ht : 0 < L*q := by positivity
  obtain ⟨B,hB,hS,hnum⟩ := iterate_cover base hm0 hr (pattern_uniform b H) ht hτ
    (expense_nonneg ht hscale) (show 0 < M by unfold M;positivity) hc z univ hmass
  refine ⟨B.image (template b),?_,?_,?_⟩
  · intro I _ hi
    obtain ⟨S,hS,hsub⟩ := hB _ (subset_univ _) (pattern_free b I hi)
    exact ⟨_,mem_image_of_mem _ hS,contains_of_sub b hsub⟩
  · intro C hC
    obtain ⟨S,hS',rfl⟩ := mem_image.mp hC
    exact (Nat.cast_le.mpr (pattern_count b H S)).trans (hS _ hS')
  have hm' : m ≤ 2*n^l := by
    rw [hm,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  apply ((Nat.cast_le.mpr card_image_le).trans hnum).trans
  apply Real.exp_le_exp.mpr
  have h := coding_cost (r := r) ha hn3 hm' hL (le_refl q)
    (show 2*z*(r:ℝ)*scale r*L*(1+a) ≤ c from le_max_right _ _)
  change _ ≤ c*(n:ℝ)^((l:ℝ)-a)*log n
  rw [sub_eq_add_neg,Real.rpow_add hn0,Real.rpow_natCast]
  exact h.trans (le_of_eq (by unfold q; ring))

private def draw (w : STEdgeType n l → Bool) : STEdges n :=
  (univ.filter fun a => w a).map ⟨Subtype.val,Subtype.val_injective⟩

private def avoids (l : ℕ) (H : STEdges h) (I : STEdges n) : Prop :=
  ∀ f, ¬colorCopy H (painted I l) f

private noncomputable def trials (H : STEdges h) (n l : ℕ) :=
  univ.filter (fun w : STEdgeType n l → Bool => avoids l H (draw w))

private noncomputable def weight (p : ℝ) (w : STEdgeType n l → Bool) :=
  ∏ a, if w a then p else 1-p

private noncomputable def chance (H : STEdges h) (n l : ℕ) (p : ℝ) :=
  ∑ w ∈ trials H n l, weight p w

private noncomputable def fits (C : STTemplate n l) :=
  Fintype.piFinset (fun e => univ.filter fun b : Bool =>
    if b then e ∈ C.red else e ∈ C.blue)

private lemma draw_mem (w : STEdgeType n l → Bool) (a : STEdgeType n l) :
    a.val ∈ draw w ↔ w a = true := by
  rw [draw,show a.val = (⟨Subtype.val,Subtype.val_injective⟩ :
    STEdgeType n l ↪ Finset (Fin n)) a from rfl,mem_map',mem_filter,and_iff_right (mem_univ _)]

private lemma fits_iff (C : STTemplate n l) (w : STEdgeType n l → Bool) :
    w ∈ fits C ↔ containsI C (draw w) := by
  rw [fits,Fintype.mem_piFinset,containsI]
  refine forall_congr' fun a => ?_
  cases h : w a <;> simp [draw_mem,h]

private lemma fit_entire {C : STTemplate n l} {I : STEdges n} (h : containsI C I) :
    C.red ∪ C.blue = univ := by
  apply eq_univ_of_forall
  intro a
  rw [mem_union]
  exact (Classical.em (a.val ∈ I)).imp (h a).1 (h a).2

private lemma weight_ok {p : ℝ} (hp : 0 < p) (hp' : p < 1) (w : STEdgeType n l → Bool) :
    0 ≤ weight p w := prod_nonneg fun _ _ => by split <;> linarith

private lemma prob_lower {p : ℝ} (hp : 0 < p) (hp' : p < 1) (C : STTemplate n l)
    (he : C.red ∪ C.blue = univ) (hf : ∀ f, ¬colorCopy H C f) :
    (2:ℝ)^(-price C p) ≤ chance H n l p := by
  have h : (∑ w ∈ fits C,weight p w) = (2:ℝ)^(-price C p) :=
    prove_claim_13 n l _ _ he p hp hp'
  rw [← h]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => weight_ok hp hp' w)
  intro w hw
  have hfit := (fits_iff _ _).mp hw
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro f hh
  apply hf f
  intro a
  exact ⟨fun h => (hfit _).1 (mem_filter.mp ((hh a).1 h)).2,
    fun h => (hfit _).2 (mem_filter.mp ((hh a).2 h)).2⟩

private lemma prob_upper {p D : ℝ} (hp : 0 < p) (hp' : p < 1)
    (F : Finset (STTemplate n l))
    (hcov : ∀ I : STEdges n, stℓGraph l I → avoids l H I → ∃ C ∈ F, containsI C I)
    (hc : ∀ C ∈ F, C.red ∪ C.blue = univ → D ≤ price C p) :
    chance H n l p ≤ F.card * (2:ℝ)^(-D) := by
  let B := F.filter (fun C => C.red ∪ C.blue = univ)
  have hsub (w : STEdgeType n l → Bool) (hw : w ∈ trials H n l) :
      weight p w ≤ ∑ C ∈ B, if w ∈ fits C then weight p w else 0 := by
    obtain ⟨C,hC,h'⟩ := hcov (draw w) (by
      intro E hE
      obtain ⟨a,_,rfl⟩ := mem_map.mp hE
      exact a.property) (mem_filter.mp hw).2
    have hmem : C ∈ B := mem_filter.mpr ⟨hC,fit_entire h'⟩
    simpa only [ite_eq_left ((fits_iff C w).mpr h')] using single_le_sum
      (f := fun J => if w ∈ fits J then weight p w else 0)
      (fun J _ => by split; exact weight_ok hp hp' _;exact le_rfl) hmem
  apply (sum_le_sum hsub).trans
  rw [sum_comm]
  have hcost (C) (hC : C ∈ B) :
      (∑ w ∈ trials H n l, if w ∈ fits C then weight p w else 0) ≤ (2:ℝ)^(-D) := by
    obtain ⟨hcf,he⟩ := mem_filter.mp hC
    rw [sum_ite_mem]
    apply (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun w _ _ => weight_ok hp hp' w)).trans
    have h : (∑ w ∈ fits C,weight p w) = (2:ℝ)^(-price C p) :=
      prove_claim_13 n l _ _ he p hp hp'
    rw [h]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hc _ hcf he))
  apply (sum_le_sum hcost).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

private def opposite (H : STEdges h) (a : STEdgeType h l) (n : ℕ) : STTemplate n l :=
  if a.val ∈ H then ⟨∅,univ⟩ else ⟨univ,∅⟩

private lemma opposite_ok (H : STEdges h) (a : STEdgeType h l) (n : ℕ) :
    let C := opposite H a n
    C.red ∪ C.blue = univ ∧ ∀ f, ¬colorCopy H C f := by
  refine ⟨by unfold opposite; split <;> simp,?_⟩
  intro f hf
  by_cases h : a.val ∈ H
  · simpa [opposite,h] using (hf a).1 h
  simpa [opposite,h] using (hf a).2 h

private lemma least_template (H : STEdges h) (a : STEdgeType h l) (p : ℝ) (n : ℕ) :
    ∃ C : STTemplate n l, C.red ∪ C.blue = univ ∧ (∀ f, ¬colorCopy H C f) ∧
      price C p ≤ bestPrice H n l p ∧ bestPrice H n l p ≤ price (opposite H a n) p := by
  let T : Finset (STTemplate n l) :=
    (univ : Finset (Finset (STEdgeType n l) × Finset (STEdgeType n l))).image fun x => ⟨x.1,x.2⟩
  let A := T.filter fun C => C.red ∪ C.blue = univ ∧ ∀ f, ¬colorCopy H C f
  have hall (C : STTemplate n l) : C ∈ T :=
    mem_image.mpr ⟨(C.red,C.blue),mem_univ _,rfl⟩
  have h0 : opposite H a n ∈ A := mem_filter.mpr ⟨hall _,opposite_ok _ _ _⟩
  obtain ⟨C,hC,hmin⟩ := A.exists_min_image (fun J => price J p) ⟨_,h0⟩
  obtain ⟨_,he,hf⟩ := mem_filter.mp hC
  have h : IsLeast {x : ℝ | ∃ J : STTemplate n l, J.red ∪ J.blue = univ ∧
      (∀ f, ¬colorCopy H J f) ∧ x = price J p} (price C p) := by
    refine ⟨⟨C,he,hf,rfl⟩,?_⟩
    rintro _ ⟨J,hj,hh,rfl⟩
    exact hmin J (mem_filter.mpr ⟨hall _,hj,hh⟩)
  exact ⟨C,he,hf,h.csInf_eq.ge,h.csInf_eq.le.trans (hmin _ h0)⟩

private lemma lower_bound (H : STEdges h) (a : STEdgeType h l) (hn : l ≤ n)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (2:ℝ)^(-colorLimit H l p*(n.choose l:ℝ)) ≤ chance H n l p := by
  let β := if a.val ∈ H then -logb 2 (1-p) else -logb 2 p
  have hb : BddAbove (Set.range fun j : ℕ =>
      bestPrice H (j+l) l p/((j+l).choose l:ℝ)) := by
    refine ⟨β,?_⟩
    rintro _ ⟨j,rfl⟩
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left l j)))).mpr
    obtain ⟨_,_,_,_,h⟩ := least_template H a p (j+l)
    apply h.trans
    by_cases h' : a.val ∈ H <;> simp [price,opposite,β,h'] <;> linarith
  obtain ⟨C,he,hf,hmin,_⟩ := least_template H a p n
  apply le_trans _ (prob_lower hp hp' C he hf)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : bestPrice H n l p/(n.choose l:ℝ) ≤ colorLimit H l p :=
    le_csSup hb ⟨n-l,by simp only [Nat.sub_add_cancel hn]⟩
  linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hn))).mp h]

private lemma extend_edge (a : STEdgeType h l) (b : STEdgeType n l) (hn : h ≤ n) :
    ∃ f : Labels h n, sendEdge f a = b := by
  let e := Fin.castLEEmb hn
  let g : a.val ≃ b.val := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,a.property,b.property])
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair
    (fun i : a.val => e i.val) (fun i => (g i).val)
    (e.injective.comp Subtype.val_injective) (Subtype.val_injective.comp g.injective)
  refine ⟨e.trans p.toEmbedding,Subtype.ext ?_⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    exact (hp ⟨u,hu⟩).symm ▸ (g ⟨u,hu⟩).property
  rw [b.property,(sendEdge (e.trans p.toEmbedding) a).property]

private lemma tiny_cover (a : STEdgeType h l) (hr : h.choose l ≤ 1) (hn : h ≤ n)
    (I : STEdges n) (hi : avoids l H I) : containsI (opposite H a n) I := by
  intro b
  obtain ⟨f,hf⟩ := extend_edge a b hn
  have hnot : ¬ ((a.val ∈ H → b.val ∈ I) ∧ (a.val ∉ H → b.val ∉ I)) := by
    intro h
    apply hi f
    intro x
    have he : x = a := Fintype.card_le_one_iff.mp (by rwa [edge_univ]) x a
    subst x
    simpa [painted,hf] using h
  by_cases h : a.val ∈ H <;> simp [opposite,h] at hnot ⊢ <;> assumption

private lemma prefactor {c a δ : ℝ} (hc : 0 < c) (ha : 0 < a) (hd : 0 < δ) (l : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, exp (c*(n:ℝ)^((l:ℝ)-a)*log n) ≤
      (2:ℝ)^(δ*(n.choose l:ℝ)) := by
  let A := c*((2:ℝ)^l*l.factorial)
  have hA : 0 < A := by unfold A; positivity
  have h := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpos : 0 < δ*log 2/A := by have := log_pos (by norm_num : (1:ℝ) < 2);positivity
  filter_upwards [Filter.eventually_ge_atTop (2*l+1),h.eventually (gt_mem_nhds hpos)] with n hn ht
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (by omega : 1 ≤ n))
  have hq : log n/(n:ℝ)^a ≤ δ*log 2/A := le_of_lt ht
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp,
    rpow_sub hn0,rpow_natCast]
  calc
    _ = c*((n:ℝ)^l)*(log n/(n:ℝ)^a) := by ring
    _ ≤ c*((2:ℝ)^l*l.factorial*n.choose l)*(log n/(n:ℝ)^a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scale_bound (by omega)) hc.le)
        (by positivity)
    _ = log n/(n:ℝ)^a*A*(n.choose l:ℝ) := by unfold A; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hA).mp hq)
        (Nat.cast_nonneg (α := ℝ) (n.choose l))]

private lemma few_templates (ht : claim_10) (H : STEdges h) (hu : stℓGraph l H)
    (a : STEdgeType h l) {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ F : Finset (STTemplate n l),
      (∀ I, stℓGraph l I → avoids l H I → ∃ C ∈ F, containsI C I) ∧
      (∀ C ∈ F, ((occurrences H (colorCopy H C)).card:ℝ) ≤ η*(n:ℝ)^h) ∧
      (F.card:ℝ) ≤ (2:ℝ)^(δ*(n.choose l:ℝ)) := by
  by_cases hr : 2 ≤ h.choose l
  · obtain ⟨_,hh⟩ := valid_rank hr
    have h1 : (1:ℝ) < h.choose l := by exact_mod_cast hr
    have ha : 0 < ((h:ℝ)-l)/((h.choose l:ℝ)-1) :=
      div_pos (sub_pos.mpr (by exact_mod_cast hh)) (sub_pos.mpr h1)
    obtain ⟨c,hc,N,h⟩ := ht h l H hu hr η hη
    filter_upwards [Filter.eventually_ge_atTop N,prefactor hc ha hd l] with n hn hp
    obtain ⟨F,hcov,hs,hb⟩ := h n hn
    exact ⟨F,hcov,hs,hb.trans hp⟩
  filter_upwards [Filter.eventually_ge_atTop h] with n hn
  let C := opposite H a n
  refine ⟨{C},fun I _ hi => ⟨C,mem_singleton_self _,tiny_cover a (by omega) hn I hi⟩,
    ?_,?_⟩
  · intro D hD
    obtain rfl := mem_singleton.mp hD
    have he : occurrences H (colorCopy H C) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨f,hf,_⟩ := mem_image.mp hy
      exact (opposite_ok H a n).2 f (mem_filter.mp hf).2
    rw [he,card_empty,Nat.cast_zero]
    positivity
  rw [card_singleton,Nat.cast_one]
  exact Real.one_le_rpow (by norm_num) (by positivity)

private lemma upper_bound (ht : claim_10) (hh : l ≤ h) (H : STEdges h)
    (hu : stℓGraph l H) (a : STEdgeType h l) {p δ : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hd : 0 < δ) (hd' : δ < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      chance H n l p ≤ (2:ℝ)^(-(colorLimit H l p-2*δ)*(n.choose l:ℝ)) := by
  obtain ⟨N,η,hη,hcost⟩ := super74 h l hh H hu δ p hd hd' hp hp'
  filter_upwards [Filter.eventually_ge_atTop N,few_templates ht H hu a hη hd] with n hn hf
  obtain ⟨F,hcov,hsmall,hcard⟩ := hf
  let D := (colorLimit H l p-δ)*(n.choose l:ℝ)
  have h : ∀ C ∈ F, C.red ∪ C.blue = univ → D ≤ price C p :=
    fun C hC he => hcost n hn C he (hsmall C hC)
  apply ((prob_upper hp hp' F hcov h).trans
    (mul_le_mul_of_nonneg_right hcard (by positivity))).trans
  rw [← Real.rpow_add (by norm_num)]
  exact le_of_eq (congrArg (fun x : ℝ => (2:ℝ)^x) (by unfold D;ring))

private lemma probability_thm (ht : claim_10) : claim_16 := by
  intro h l hh H hu p hp hp'
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (STEdgeType h l) by
    rw [edge_univ];exact Nat.choose_pos hh)
  let D := colorLimit H l p
  let P (n : ℕ) := chance H n l p
  let K (n : ℕ) := (n.choose l:ℝ)
  let e (n : ℕ) := -logb 2 (P n)/K n-D
  have hK (n : ℕ) (hn : l ≤ n) : 0 < K n := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hl (n : ℕ) (hn : l ≤ n) : (2:ℝ)^(-D*K n) ≤ P n := lower_bound H a hn hp hp'
  have hP (n : ℕ) (hn : l ≤ n) : 0 < P n := (show (0:ℝ) < (2:ℝ)^(-D*K n)
    by positivity).trans_le (hl n hn)
  refine ⟨e,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    let δ := min (ε/3) (1/2)
    have hd : 0 < δ := by unfold δ; positivity
    have hd' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have he' : 2*δ < ε := by linarith [show δ ≤ ε/3 from min_le_left _ _]
    filter_upwards [Filter.eventually_ge_atTop l,upper_bound ht hh H hu a hp hp' hd hd']
      with n hn hx
    have h1 := (logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (hP n hn)).mpr
      (hl n hn)
    rw [logb_rpow (by norm_num) (by norm_num)] at h1
    have h2 : logb 2 (P n) ≤ -(D-2*δ)*K n :=
      (logb_le_iff_le_rpow (by norm_num) (hP n hn)).mpr hx
    rw [Real.dist_eq,sub_zero,abs_lt]
    unfold e
    have h3 : -logb 2 (P n)/K n ≤ D := (div_le_iff₀ (hK n hn)).mpr (by linarith)
    have h4 : D-2*δ ≤ -logb 2 (P n)/K n := (le_div_iff₀ (hK n hn)).mpr (by linarith)
    constructor <;> linarith
  filter_upwards [Filter.eventually_ge_atTop l] with n hn
  have heq : P n = (2:ℝ)^(-(D+e n)*K n) := by
    rw [show -(D+e n)*K n = logb 2 (P n) by
      unfold e
      have := hK n hn
      field_simp
      ring]
    exact (rpow_logb (by norm_num) (by norm_num) (hP n hn)).symm
  change (∑ w : STEdgeType n l → Bool, if avoids l H (draw w) then weight p w else 0) =
    (2:ℝ)^(-(D+e n)*K n)
  rw [← sum_filter]
  exact heq

theorem prove_claim_10 : Audit.A4248.claim_10 := template_thm Audit.A4248.prove_claim_39

theorem prove_claim_16 : Audit.A4248.claim_16 := probability_thm prove_claim_10

end Sub.S8510
