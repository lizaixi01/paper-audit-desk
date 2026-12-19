import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8099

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

theorem prove_claim_73 : Audit.A4248.claim_73 := by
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

theorem prove_claim_74 : Audit.A4248.claim_74 := by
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

variable {α : Type} [DecidableEq α] {R : α → α → Prop} {S : Finset α}

private def noP4 (R : α → α → Prop) : Prop :=
  ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    R x y → R y z → R z w → ¬R x z → ¬R x w → ¬R y w → False

private def across (R : α → α → Prop) (S : Finset α) : Prop :=
  ∀ T ⊆ S, T.Nonempty → (S \ T).Nonempty → ∃ u ∈ T, ∃ v ∈ S \ T, R u v

omit [DecidableEq α] in
private lemma complement_noP4 (hs : ∀ x y, R x y ↔ R y x) (h : noP4 R) :
    noP4 (fun x y => ¬R x y) := by
  intro a b c d hab hac had hbc hbd hcd ha hb hc h1 h2 h3
  exact h c a d b hac.symm hcd hbc.symm had hab hbd.symm
    ((hs a c).mp (not_not.mp h1)) (not_not.mp h2) ((hs b d).mp (not_not.mp h3))
    hc (mt (hs c b).mp hb) ha

private lemma crosses_side (h : across R S) {x : α} (hx : x ∈ S)
    {A B : Finset α} (hu : A ∪ B = S.erase x)
    (ha : A.Nonempty) (hem : ∀ a ∈ A, ∀ b ∈ B, ¬ R a b) :
    ∃ a ∈ A, R a x := by
  have hsub : A ⊆ S.erase x := hu ▸ subset_union_left
  obtain ⟨a,ha,b,hb,hr⟩ := h A (hsub.trans (erase_subset _ _)) ha
    ⟨x,mem_sdiff.mpr ⟨hx, fun he => (mem_erase.mp (hsub he)).1 rfl⟩⟩
  refine ⟨a,ha,?_⟩
  rcases eq_or_ne b x with rfl|hne
  · exact hr
  have ht := mem_erase.mpr ⟨hne,(mem_sdiff.mp hb).1⟩
  rw [←hu] at ht
  exact (hem a ha b ((mem_union.mp ht).resolve_left (mem_sdiff.mp hb).2) hr).elim

private lemma forced_hub (hs : ∀ x y, R x y ↔ R y x) (hp : noP4 R)
    (h : across R S) {x : α} (hx : x ∈ S)
    {A B : Finset α} (hu : A ∪ B = S.erase x) (hd : Disjoint A B)
    (hb : B.Nonempty) (hem : ∀ a ∈ A, ∀ b ∈ B, ¬ R a b) :
    ∀ a ∈ A, R a x := by
  obtain ⟨w,hw,hwx⟩ := crosses_side h hx (by rw [union_comm]; exact hu : B ∪ A = S.erase x)
    hb (fun b hB a hA => mt (hs b a).mp (hem _ hA _ hB))
  intro a ha
  by_contra hx'
  let U := A.filter (fun i => ¬ R i x)
  have hsub : A ⊆ S.erase x := hu ▸ subset_union_left
  have hsub' : B ⊆ S.erase x := hu ▸ subset_union_right
  have ht : U ⊆ S.erase x := (filter_subset _ _).trans hsub
  obtain ⟨i,hi,j,hj,hR⟩ := h U (ht.trans (erase_subset _ _))
    ⟨a,mem_filter.mpr ⟨ha,hx'⟩⟩ ⟨x,mem_sdiff.mpr ⟨hx,fun e => (mem_erase.mp (ht e)).1 rfl⟩⟩
  obtain ⟨hiA,hix⟩ := mem_filter.mp hi
  obtain ⟨hjS,hjU⟩ := mem_sdiff.mp hj
  have hjx : j ≠ x := by rintro rfl; contradiction
  have hjA : j ∈ A := by
    have hm := mem_erase.mpr ⟨hjx,hjS⟩
    rw [←hu] at hm
    exact (mem_union.mp hm).resolve_right fun hB => hem i hiA j hB hR
  have hjr : R j x := of_not_not fun e => hjU (mem_filter.mpr ⟨hjA,e⟩)
  exact hp i j x w (fun e => hjU (e ▸ hi)) (mem_erase.mp (ht hi)).1
    (fun e => disjoint_left.mp hd hiA (e.symm ▸ hw)) hjx
    (fun e => disjoint_left.mp hd hjA (e.symm ▸ hw))
    (mem_erase.mp (hsub' hw)).1.symm hR hjr ((hs w x).mp hwx) hix
    (hem _ hiA _ hw) (hem _ hjA _ hw)

private lemma missing_cut (h : ¬ across R S) :
    ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = S ∧ Disjoint A B ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ R a b := by
  unfold across at h
  push Not at h
  obtain ⟨A,hA,ha,hb,hem⟩ := h
  exact ⟨A,S \ A,ha,hb,union_sdiff_of_subset hA,
    disjoint_left.mpr fun x hx he => (mem_sdiff.mp he).2 hx,hem⟩

private lemma both_connected (hs : ∀ x y, R x y ↔ R y x) (hp : noP4 R)
    (h : across R S) (hc : across (fun x y => ¬R x y) S)
    {x : α} (hx : x ∈ S) (ht : (S.erase x).Nonempty) : across R (S.erase x) := by
  by_contra hn
  obtain ⟨A,B,ha,hb,hu,hd,hem⟩ := missing_cut hn
  obtain ⟨u,hu',v,hv,hne⟩ := hc (S.erase x) (erase_subset _ _) ht
    ⟨x,mem_sdiff.mpr ⟨hx,notMem_erase _ _⟩⟩
  have hvx : v = x := by
    by_contra hv'
    exact (mem_sdiff.mp hv).2 (mem_erase.mpr ⟨hv',(mem_sdiff.mp hv).1⟩)
  subst v
  rw [←hu] at hu'
  apply hne
  rcases mem_union.mp hu' with hi|hi
  · exact forced_hub hs hp h hx hu hd hb hem u hi
  exact forced_hub hs hp h hx (by rw [union_comm,hu]) hd.symm ha
    (fun b hB a hA => mt (hs b a).mp (hem _ hA _ hB)) u hi

private lemma separate (hs : ∀ x y, R x y ↔ R y x) (hp : noP4 R)
    (S : Finset α) (hn : 2 ≤ S.card) : ¬across R S ∨ ¬across (fun x y => ¬R x y) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_contra! hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have hc := card_erase_of_mem hx
    have he : (S.erase x).Nonempty := card_pos.mp (by omega)
    rcases eq_or_lt_of_le hn with hn'|hn'
    · obtain ⟨y,hy⟩ := card_eq_one.mp (show (S.erase x).card = 1 by omega)
      have hm : (S \ S.erase x).Nonempty := ⟨x,mem_sdiff.mpr ⟨hx,notMem_erase _ _⟩⟩
      have hv (a : α) (ha : a ∈ S \ S.erase x) : a = x := by
        by_contra ht
        exact (mem_sdiff.mp ha).2 (mem_erase.mpr ⟨ht,(mem_sdiff.mp ha).1⟩)
      obtain ⟨i,hi,j,hj,hij⟩ := hh.1 _ (erase_subset x S) he hm
      obtain ⟨a,ha,b,hb,hab⟩ := hh.2 _ (erase_subset x S) he hm
      rw [hy,mem_singleton] at hi ha
      rw [hi,hv j hj] at hij
      exact hab (by rwa [ha,hv b hb])
    rcases ih _ (erase_ssubset hx) (by omega) with h|h
    · exact h (both_connected hs hp hh.1 hh.2 hx he)
    exact h (both_connected (fun i j => not_congr (hs i j)) (complement_noP4 hs hp)
      hh.2 (by simpa using hh.1) hx he)

private def twinPair (R : α → α → Prop) (S : Finset α) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ z ∈ S, z ≠ x → z ≠ y → (R x z ↔ R y z)

private lemma extend_pair {A B : Finset α} (ht : twinPair R A)
    (he : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, R a b ↔ R c b) :
    twinPair R (A ∪ B) := by
  obtain ⟨x,hx,y,hy,hxy,h⟩ := ht
  refine ⟨x,mem_union_left _ hx,y,mem_union_left _ hy,hxy,fun z hz hzx hzy => ?_⟩
  exact (mem_union.mp hz).elim (fun ha => h z ha hzx hzy) (fun hb => he x hx z hb y hy)

private lemma twins (hs : ∀ x y, R x y ↔ R y x) (hp : noP4 R)
    (S : Finset α) (hn : 2 ≤ S.card) : twinPair R S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨A,B,ha,hb,hu,hd,hcut⟩ :
        ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = S ∧ Disjoint A B ∧
          ((∀ a ∈ A, ∀ b ∈ B, ¬R a b) ∨ (∀ a ∈ A, ∀ b ∈ B, R a b)) := by
      rcases separate hs hp S hn with h|h
      · obtain ⟨A,B,ha,hb,hu,hd,hh⟩ := missing_cut h
        exact ⟨A,B,ha,hb,hu,hd,.inl hh⟩
      obtain ⟨A,B,ha,hb,hu,hd,hh⟩ := missing_cut h
      exact ⟨A,B,ha,hb,hu,hd,.inr (by simpa using hh)⟩
    subst S
    have hc := card_union_of_disjoint hd
    have h1 := ha.card_pos
    have h2 := hb.card_pos
    by_cases hA : 2 ≤ A.card
    · have hsub : A ⊂ A ∪ B := ⟨subset_union_left,fun h => by have := card_le_card h; omega⟩
      apply extend_pair (ih _ hsub hA)
      intro x hx y hy z hz
      rcases hcut with h|h <;> simp [h _ hx _ hy,h _ hz _ hy]
    by_cases hB : 2 ≤ B.card
    · have hsub : B ⊂ A ∪ B := ⟨subset_union_right,fun h => by have := card_le_card h; omega⟩
      rw [union_comm]
      apply extend_pair (ih _ hsub hB)
      intro x hx y hy z hz
      rw [hs x y, hs z y]
      rcases hcut with h|h <;> simp [h _ hy _ hx,h _ hy _ hz]
    obtain ⟨x,hx⟩ := card_eq_one.mp (show A.card = 1 by omega)
    obtain ⟨y,hy⟩ := card_eq_one.mp (show B.card = 1 by omega)
    subst A
    subst B
    have hne : x ≠ y := disjoint_singleton.mp hd
    exact ⟨x,by simp, y,by simp,hne,by simp⟩

private abbrev Choice (α : Type) := α × α × Bool

private def cloneAt (e : Choice α) (R : α → α → Prop) (i j : α) : Prop :=
  if i = e.1 then
    if j = e.1 then False else if j = e.2.1 then e.2.2 = true else R e.2.1 j
  else if j = e.1 then
    if i = e.2.1 then e.2.2 = true else R i e.2.1
  else R i j

private def decode : List (Choice α) → α → α → Prop
  | [] => fun _ _ => False
  | e :: L => cloneAt e (decode L)

private lemma encode (hs : ∀ x y, R x y ↔ R y x) (hp : noP4 R) (h0 : ∀ x, ¬ R x x)
    (S : Finset α) :
    ∃ L : List (Choice α), L.length = S.card ∧ ∀ i ∈ S, ∀ j ∈ S, decode L i j ↔ R i j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact ⟨[],by simp,by simp⟩
    rcases lt_or_ge S.card 2 with ht|ht
    · obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card=1 by have := hn.card_pos; omega)
      exact ⟨[(x,x,false)],by simp, by simp [decode,cloneAt,h0]⟩
    obtain ⟨x,hx,y,hy,hxy,he⟩ := twins hs hp S ht
    obtain ⟨L,hl,hL⟩ := ih (S.erase x) (erase_ssubset hx)
    have hym := mem_erase.mpr ⟨hxy.symm,hy⟩
    refine ⟨(x,y,decide (R x y))::L, by rw [List.length_cons,hl,card_erase_of_mem hx]; omega,?_⟩
    intro i hi j hj
    rcases eq_or_ne i x with rfl|hi'
    · rcases eq_or_ne j i with rfl|hj'
      · simp [decode,cloneAt,h0]
      rcases eq_or_ne j y with rfl|hj''
      · simp [decode,cloneAt,hj']
      simp [decode,cloneAt,hj',hj'',hL _ hym _ (mem_erase.mpr ⟨hj',hj⟩),he j hj hj' hj'']
    rcases eq_or_ne j x with rfl|hj'
    · rcases eq_or_ne i y with rfl|hi''
      · simp [decode,cloneAt,hi',hs j i]
      have htt := hL _ (mem_erase.mpr ⟨hi',hi⟩) _ hym
      have he' := he i hi hi' hi''
      simp only [decode,cloneAt,ite_eq_right hi',ite_true,ite_eq_right hi'']
      rw [htt,hs i y, ← he', hs]
    simp only [decode,cloneAt,ite_eq_right hi',ite_eq_right hj']
    exact hL i (mem_erase.mpr ⟨hi',hi⟩) j (mem_erase.mpr ⟨hj',hj⟩)

private noncomputable def readEdges (seq : Fin n → Choice (Fin n)) : STEdges n := by
  classical
  exact (samples n 2).filter fun a => ∃ u v, a = {u,v} ∧ decode (List.ofFn seq) u v

private lemma encoded_graph (C : STEdges n) (hc : stℓGraph 2 C)
    (hp : noP4 (fun i j => ({i,j} : Finset (Fin n)) ∈ C)) :
    ∃ seq : Fin n → Choice (Fin n), readEdges seq = C := by
  have hs (i j : Fin n) : ({i,j}:Finset (Fin n)) ∈ C ↔ ({j,i}:Finset (Fin n)) ∈ C := by
    rw [pair_comm]
  have hn (x : Fin n) : ({x,x}:Finset (Fin n)) ∉ C := by
    intro h
    have := hc _ h
    simp at this
  obtain ⟨L,hl,hL⟩ := encode hs hp hn univ
  rw [card_univ,Fintype.card_fin] at hl
  obtain ⟨seq,hseq⟩ : ∃ seq : Fin n → Choice (Fin n), List.ofFn seq = L := by
    suffices ht : ∀ (m : ℕ), L.length = m → ∃ f : Fin m → Choice (Fin n), List.ofFn f = L from
      ht n hl
    rintro _ rfl
    exact ⟨L.get,by simp⟩
  refine ⟨seq,?_⟩
  ext e
  rw [readEdges,mem_filter,hseq]
  constructor
  · rintro ⟨_,u,v,rfl,h⟩
    exact (hL u (mem_univ _) v (mem_univ _)).mp h
  intro he
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,hc e he⟩,?_⟩
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (hc e he)
  exact ⟨u,v,rfl,(hL u (mem_univ _) v (mem_univ _)).mpr he⟩

private def fourChain : STEdges 4 := {{0,1},{1,2},{2,3}}

private lemma chain_pairs (a : STEdgeType 4 2) :
    (a.val ∈ fourChain ∧ (a.val = {0,1} ∨ a.val = {1,2} ∨ a.val = {2,3})) ∨
    (a.val ∉ fourChain ∧ (a.val = {0,2} ∨ a.val = {0,3} ∨ a.val = {1,3})) := by
  revert a
  decide +kernel

private def hasChain (C : STEdges n) (f : Fin 4 ↪ Fin n) :=
  ∀ a : STEdgeType 4 2,
    (a.val ∈ fourChain → a.val.map f ∈ C) ∧ (a.val ∉ fourChain → a.val.map f ∉ C)

private lemma no_chain (C : STEdges n) (h : ∀ f, ¬ hasChain C f) :
    noP4 (fun x y => ({x,y} : Finset (Fin n)) ∈ C) := by
  intro x y z w hxy hxz hxw hyz hyw hzw he1 he2 he3 hn1 hn2 hn3
  let g : Fin 4 → Fin n := ![x,y,z,w]
  have hi : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;> grind
  let f : Fin 4 ↪ Fin n := ⟨g,hi⟩
  apply h f
  intro a
  rcases chain_pairs a with ⟨ha,he⟩|⟨ha,he⟩
  · refine ⟨fun _ => ?_, fun hna => (hna ha).elim⟩
    rcases he with he|he|he <;> rw [he,map_insert,map_singleton] <;> assumption
  refine ⟨fun hna => (ha hna).elim,fun _ => ?_⟩
  rcases he with he|he|he <;> rw [he,map_insert,map_singleton] <;> assumption

private lemma encoding_estimate (n : ℕ) (hn : 2 ≤ n) :
    ((Fintype.card (Fin n → Choice (Fin n)) : ℕ):ℝ) ≤ (n:ℝ)^((3:ℝ)*n) := by
  have hsize : Fintype.card (Fin n → Choice (Fin n)) ≤ n^(3*n) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    apply Nat.pow_le_pow_left
    simp only [Choice, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)) (by
      rw [show n^3 = n*(n*n) by ring])
  rw [show (3:ℝ)*n = ((3*n:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
  exact_mod_cast hsize

theorem prove_claim_12 : Audit.A4248.claim_12 := by
  refine ⟨3, by norm_num, 2, fun n hn => ?_⟩
  refine le_trans ?_ (encoding_estimate n hn)
  norm_cast
  refine le_trans (card_le_card (t := univ.image (readEdges (n := n))) ?_)
    (card_image_le.trans (by rw [card_univ]))
  intro C hC
  have hs := (mem_filter.mp hC).1
  have hf := (mem_filter.mp hC).2
  have hu : stℓGraph 2 C := fun a ha => (mem_powersetCard.mp ((mem_powerset.mp hs) ha)).2
  have hnc : ∀ f, ¬ hasChain C f := by
    intro f hh
    apply hf f
    intro a
    exact ⟨fun he => mem_filter.mpr ⟨mem_univ _,(hh a).1 he⟩,
      fun he => mem_filter.mpr ⟨mem_univ _,(hh a).2 he⟩⟩
  obtain ⟨seq,hseq⟩ := encoded_graph C hu (no_chain C hnc)
  exact mem_image.mpr ⟨seq,mem_univ _,hseq⟩

end Sub.S8099
