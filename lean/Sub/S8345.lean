import Mathlib
import Audit.A3375

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8345

open Audit.A3375

open Finset

-- Label the designated edge by 0,...,k-1 and its complement by k,...,n-1.
private noncomputable def position (A : RV) (x : ℕ) :=
  if hx : x ∈ A then (A.equivFin ⟨x,hx⟩).val else 0

private lemma pos_lt {A : RV} {x : ℕ} (hx : x ∈ A) : position A x < A.card := by
  rw [position,dite_eq_left hx]
  exact Fin.isLt _

private lemma pos_inj {A : RV} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (he : position A x = position A y) : x = y := by
  rw [position,position,dite_eq_left hx,dite_eq_left hy] at he
  exact congrArg Subtype.val (A.equivFin.injective (Fin.ext he))

private lemma interval_labels {V D : RV} (hD : D ⊆ V) :
    ∃ a : ℕ → ℕ, Set.InjOn a (V : Set ℕ) ∧ (∀ x ∈ V, a x < V.card) ∧
      (∀ x ∈ D, a x < D.card) ∧ (∀ x ∈ V, x ∉ D → D.card ≤ a x) := by
  let a := fun x => if x ∈ D then position D x else D.card + position (V \ D) x
  have ha (x : ℕ) (hx : x ∈ D) : a x < D.card := by simpa [a,hx] using pos_lt hx
  have hb (x : ℕ) (_ : x ∈ V) (hx : x ∉ D) : D.card ≤ a x := by simp [a,hx]
  refine ⟨a,?_,?_,ha,hb⟩
  · intro x hx y hy he
    by_cases h : x ∈ D
    · by_cases k : y ∈ D
      · exact pos_inj h k (by simpa [a,h,k] using he)
      · exact (not_lt_of_ge (hb y hy k) (he ▸ ha x h)).elim
    by_cases k : y ∈ D
    · exact (not_lt_of_ge (hb x hx h) (he.symm ▸ ha y k)).elim
    exact pos_inj (mem_sdiff.mpr ⟨hx,h⟩ : x ∈ V \ D) (mem_sdiff.mpr ⟨hy,k⟩)
      (by simpa [a,h,k] using he)
  intro x hx
  by_cases h : x ∈ D
  · exact (ha x h).trans_le (card_le_card hD)
  have ht := pos_lt (mem_sdiff.mpr ⟨hx,h⟩ : x ∈ V \ D)
  have hc := card_sdiff_add_card_eq_card hD
  simp only [a,ite_eq_right h]
  omega

private lemma cross_sum {x y n k : ℕ} (hx : x < k) (hy : k ≤ y) (hy' : y < n) :
    (x+y)%n ≠ k-1 := by
  by_cases h : x+y < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt (by omega : x+y-n < n)]
  omega

private lemma other_endpoint {f : RE} {x : ℕ} (hf : f.1.card = 2) (hx : x ∈ f.1) :
    ∃ y ≠ x, y ∈ f.1 ∧ f.1 = {x,y} := by
  obtain ⟨y,hy,hn⟩ := exists_mem_ne (by omega : 1 < f.1.card) x
  exact ⟨y,hn,hy,rtwo_mem hf hx hy hn.symm⟩

-- With only one exceptional nonempty edge, colour every pair by the
-- sum of its labels modulo n. The colour k-1 avoids all crossing pairs.
private lemma single_exception {V : RV} {H : RH} {e : RE}
    (hv : 0 < V.card) (hh : rlin V H) (he : e ∈ H)
    (ht : ∀ f ∈ H, f ≠ e → f.1.Nonempty → f.1.card = 2) : rcol H V.card := by
  obtain ⟨a,hinj,ha,hd,hout⟩ := interval_labels (hh.1.1 e he)
  let c : RC := fun f => if f = e then e.1.card-1 else (∑ y ∈ f.1, a y)%V.card
  have pair {f : RE} (hf : f ∈ H) (hn : f ≠ e) {x : ℕ} (hx : x ∈ f.1) :
      ∃ y ∈ V, y ≠ x ∧ y ∈ f.1 ∧ f.1 = {x,y} ∧ c f = (a x + a y)%V.card := by
    obtain ⟨y,hny,hy,hy'⟩ := other_endpoint (ht f hf hn ⟨x,hx⟩) hx
    exact ⟨y,hh.1.1 f hf hy,hny,hy,hy',by simp [c,hn,hy',hny.symm]⟩
  have cross {f : RE} (hf : f ∈ H) (hn : f ≠ e) {x : ℕ} (hx : x ∈ f.1) (he' : x ∈ e.1) :
      c f ≠ c e := by
    obtain ⟨y,hy,hny,hyf,_,hc⟩ := pair hf hn hx
    have hye : y ∉ e.1 := fun h => hny (card_le_one.mp (hh.1.2 f hf e he hn)
      y (mem_inter.mpr ⟨hyf,h⟩) x (mem_inter.mpr ⟨hx,he'⟩))
    rw [hc,show c e = e.1.card-1 by simp [c]]
    exact cross_sum (hd x he') (hout y hy hye) (ha y hy)
  refine ⟨c,?_,?_⟩
  · intro b f hf g hg hne
    obtain ⟨hf,hcf⟩ := mem_filter.mp hf
    obtain ⟨hg,hcg⟩ := mem_filter.mp hg
    have hfg : c f = c g := hcf.trans hcg.symm
    refine disjoint_left.mpr ?_
    intro x hx hy
    by_cases hfe : f = e
    · subst f
      exact cross hg hne.symm hy hx hfg.symm
    by_cases hge : g = e
    · subst g
      exact cross hf hne hx hy hfg
    obtain ⟨y,hy',_,_,hfy,h1⟩ := pair hf hfe hx
    obtain ⟨z,hz',_,_,hgz,h2⟩ := pair hg hge hy
    rw [h1,h2] at hfg
    have heq : a x + a y ≡ a x + a z [MOD V.card] := hfg
    have heq' : a y ≡ a z [MOD V.card] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) heq
    have hyz := hinj hy' hz' (heq'.eq_of_lt_of_lt (ha y hy') (ha z hz'))
    apply hne
    apply hh.2 hf hg
    rw [hfy,hgz,hyz]
  have hsub : H.image c ⊆ range V.card := by
    intro i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    by_cases h : f = e
    · have := card_le_card (hh.1.1 e he)
      simp only [c,ite_eq_left h]
      omega
    simp only [c,ite_eq_right h]
    exact Nat.mod_lt _ hv
  have hc := card_le_card hsub
  rw [card_range] at hc
  exact_mod_cast hc

-- No singleton contributes to the degree, so every incidence outside
-- the graph uses at least two distinct neighbours.
private lemma graph_surplus {V : RV} {H : RH} (hh : rmult V H)
    (hs : ∀ f ∈ H, f.1.card ≠ 1) {x : ℕ} (hx : x ∈ V) :
    2*rdeg H x + 1 ≤ V.card + rdeg (rtwo H) x := by
  let I := rstarAt H x
  have bound : (∑ _e ∈ I, 2) ≤ ∑ e ∈ I,
      ((e.1.card - 1) + if e.1.card = 2 then 1 else 0) := by
    apply sum_le_sum
    intro e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    have := hs e he
    have hpos := card_pos.mpr (show e.1.Nonempty from ⟨x,hx⟩)
    split <;> omega
  have hI : I.filter (fun e => e.1.card = 2) = rstarAt (rtwo H) x := by
    ext
    simp [I,rstarAt,rtwo,and_assoc,and_comm]
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,hI,sum_const,smul_eq_mul,mul_one] at bound
  have hb := card_le_card (rnbr_sub hh x)
  rw [rnbr_card hh] at hb
  have he := card_erase_add_one hx
  change 2*I.card + 1 ≤ V.card + (rstarAt (rtwo H) x).card
  change (∑ e ∈ I, (e.1.card-1)) ≤ _ at hb
  omega

private lemma full_star {V : RV} {H : RH} (hh : rmult V H)
    (hs : ∀ f ∈ H, f.1.card ≠ 1) {x : ℕ} (hx : x ∈ rdegset V H (V.card-1)) :
    rnbr (rtwo H) x = V.erase x ∧ ∀ f ∈ H, x ∈ f.1 → f.1.card = 2 := by
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  have hb := graph_surplus hh hs hx
  have hu : rdeg H x ≤ rdeg (rtwo H) x := by omega
  constructor
  · apply eq_of_subset_of_card_le (rnbr_sub (rtwo_graph hh).1.1 x)
    rw [rnbr_graph (rtwo_graph hh),card_erase_of_mem hx]
    omega
  have heq : rstarAt (rtwo H) x = rstarAt H x :=
    eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) hu
  intro f hf hfx
  have him : f ∈ rstarAt (rtwo H) x := heq.symm ▸ (mem_filter.mpr ⟨hf,hfx⟩ : f ∈ rstarAt H x)
  exact (mem_filter.mp (mem_filter.mp him).1).2

private lemma all_outside_full {V : RV} {H : RH} {e : RE}
    (hv : 0 < V.card) (hh : rlin V H) (he : e ∈ H) (hs : ∀ f ∈ H, f.1.card ≠ 1)
    (hall : V \ e.1 ⊆ rdegset V H (V.card-1)) : rcol H V.card := by
  apply single_exception hv hh he
  intro f hf hn hne
  by_cases h : f.1 ⊆ e.1
  · have hl := hh.1.2 f hf e he hn
    rw [inter_eq_left.mpr h] at hl
    have h0 := card_pos.mpr hne
    have := hs f hf
    omega
  obtain ⟨x,hx,hxe⟩ := not_subset.mp h
  exact (full_star hh.1 hs (hall (mem_sdiff.mpr ⟨hh.1.1 f hf hx,hxe⟩))).2 f hf hx

private lemma cover_mono {A B : RH} (h : A ⊆ B) : rcover A ⊆ rcover B := by
  intro x hx
  obtain ⟨e,he,hex⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨e,h he,hex⟩

private lemma add_fresh {L : RH} {f : RE} (hm : rmatch L)
    (h : Disjoint f.1 (rcover L)) : rmatch (insert f L) := by
  have hd (g : RE) (hg : g ∈ L) : Disjoint f.1 g.1 :=
    disjoint_left.mpr fun x hx h' => disjoint_left.mp h hx (mem_biUnion.mpr ⟨g,hg,h'⟩)
  intro e he g hg hn
  rcases mem_insert.mp he with rfl|he' <;> rcases mem_insert.mp hg with rfl|hg'
  · exact (hn rfl).elim
  · exact hd g hg'
  · exact (hd e he').symm
  · exact hm e he' g hg' hn

-- Extend an arbitrary seed matching in a prescribed graph until every
-- remaining pair meets its cover.
private lemma saturate_pairs {A : RH} (ha : ∀ f ∈ A, f.1.card = 2) {L : RH}
    (hl : rmatch L) :
    ∃ M, L ⊆ M ∧ rmatch M ∧ M \ L ⊆ A ∧
       ∀ f ∈ A, ¬Disjoint f.1 (rcover M) := by
  classical
  let B := (L ∪ A).powerset.filter fun M => L ⊆ M ∧ rmatch M
  have hB : L ∈ B := mem_filter.mpr ⟨mem_powerset.mpr subset_union_left,Subset.refl _,hl⟩
  obtain ⟨M,hM,hc⟩ := exists_max_image B card ⟨L,hB⟩
  obtain ⟨hs,hm,hm'⟩ := mem_filter.mp hM
  have hs' := mem_powerset.mp hs
  refine ⟨M,hm,hm',?_,?_⟩
  · intro f hf
    obtain ⟨hf,hfl⟩ := mem_sdiff.mp hf
    exact (mem_union.mp (hs' hf)).resolve_left hfl
  intro f hf hd
  have hn : f ∉ M := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [ha f hf]; decide : 0 < f.1.card)
    exact disjoint_left.mp hd hx (mem_biUnion.mpr ⟨f,h,hx⟩)
  have hnew : insert f M ∈ B := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset (mem_union_right _ hf) hs'),
      hm.trans (subset_insert _ _),add_fresh hm' hd⟩
  have := hc _ hnew
  rw [card_insert_of_notMem hn] at this
  omega

private lemma missing_small {V : RV} {H M : RH} (hh : rmult V H)
    (hs : ∀ f ∈ H, f.1.card ≠ 1) (hm : ∀ f ∈ rtwo H, ¬Disjoint f.1 (rcover M)) :
    (rdegset V H (V.card-2) \ rcover M).card ≤ 3 := by
  let D := rdegset V H (V.card-2) \ rcover M
  by_cases h : D.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    have hg := rtwo_graph hh
    have hdj : Disjoint D (rnbr (rtwo H) x) := by
      refine disjoint_left.mpr ?_
      intro y hy hyn
      obtain ⟨hne,f,hf,hfx,hfy⟩ := rnbr_mem.mp hyn
      apply hm f hf
      rw [rtwo_mem (hg.2 f hf) hfy hfx hne]
      exact disjoint_left.mpr fun z hz hz' => by
        rcases mem_insert.mp hz with h|h
        · exact (mem_sdiff.mp hy).2 (h ▸ hz')
        exact hx' (mem_singleton.mp h ▸ hz')
    have sub : D ∪ rnbr (rtwo H) x ⊆ V :=
      union_subset (sdiff_subset.trans (filter_subset _ _))
        ((rnbr_sub hg.1.1 x).trans (erase_subset _ _))
    have hcard := card_le_card sub
    rw [card_union_of_disjoint hdj,rnbr_graph hg] at hcard
    have hb := graph_surplus hh hs hx
    change D.card ≤ 3
    omega
  change D.card ≤ 3
  simp [not_nonempty_iff_eq_empty.mp h]

private lemma all_but_one {V : RV} {H M : RH} (hh : rmult V H)
    (hs : ∀ f ∈ H, f.1.card ≠ 1)
    (hm : ∀ f ∈ rind (rtwo H) (rdegset V H (V.card-1)), ¬Disjoint f.1 (rcover M)) :
    (rdegset V H (V.card-1) \ rcover M).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hxm⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hym⟩ := mem_sdiff.mp hy
  by_contra hn
  have hnbr : y ∈ rnbr (rtwo H) x := by
    rw [(full_star hh hs hx).1]
    exact mem_erase.mpr ⟨Ne.symm hn,(mem_filter.mp hy).1⟩
  obtain ⟨_,f,hf,hfx,hfy⟩ := rnbr_mem.mp hnbr
  have he := rtwo_mem (rtwo_graph hh |>.2 f hf) hfx hfy hn
  apply hm f (mem_filter.mpr ⟨hf,he.symm ▸ insert_subset hx (singleton_subset_iff.mpr hy)⟩)
  rw [he]
  simp [disjoint_insert_left,hxm,hym]

-- If some vertex y outside the designated edge is not of full degree,
-- keep it unused while pairing the full-degree vertices. It takes the
-- only possible leftover. Another maximal extension handles degree n-2.
private lemma seed_full {V : RV} {H : RH} {e : RE} (hh : rmult V H)
    (hs : ∀ f ∈ H, f.1.card ≠ 1)
    (hn : ¬ V \ e.1 ⊆ rdegset V H (V.card-1)) :
    ∃ L, rmatch L ∧ e ∈ L ∧ L \ {e} ⊆ rtwo H ∧ rdegset V H (V.card-1) ⊆ rcover L := by
  let U := rdegset V H (V.card-1)
  let G := rtwo H
  obtain ⟨y,hy,hyu⟩ := not_subset.mp hn
  obtain ⟨hy,hye⟩ := mem_sdiff.mp hy
  have h0 : rmatch {e} := by
    intro f hf g hg hn
    exact (hn ((mem_singleton.mp hf).trans (mem_singleton.mp hg).symm)).elim
  have hg := rtwo_graph hh
  obtain ⟨M,hm,hM,hms,hmax⟩ := saturate_pairs
    (A := rind G U) (fun f hf => hg.2 f (mem_filter.mp hf).1) h0
  have hme : e ∈ M := hm (mem_singleton_self _)
  have hmg : M \ {e} ⊆ G := hms.trans (filter_subset _ _)
  by_cases hu : U ⊆ rcover M
  · exact ⟨M,hM,hme,hmg,hu⟩
  obtain ⟨x,hx,hxm⟩ := not_subset.mp hu
  have hleft : ∀ z ∈ U, z ∉ rcover M → z = x := fun z hz hzm =>
    card_le_one.mp (all_but_one hh hs hmax) z (mem_sdiff.mpr ⟨hz,hzm⟩)
      x (mem_sdiff.mpr ⟨hx,hxm⟩)
  have hym : y ∉ rcover M := by
    intro hym
    obtain ⟨f,hf,hyf⟩ := mem_biUnion.mp hym
    by_cases he : f = e
    · exact hye (he ▸ hyf)
    have hne : f ∉ ({e} : RH) := fun h => he (mem_singleton.mp h)
    exact hyu ((mem_filter.mp (hms (mem_sdiff.mpr ⟨hf,hne⟩))).2 hyf)
  have hne : x ≠ y := by intro h; exact hyu (h ▸ hx)
  have hnbr : y ∈ rnbr G x := by
    rw [(full_star hh hs hx).1]
    exact mem_erase.mpr ⟨hne.symm,hy⟩
  obtain ⟨_,f,hf,hfx,hfy⟩ := rnbr_mem.mp hnbr
  have hd : Disjoint f.1 (rcover M) := by
    rw [rtwo_mem (hg.2 f hf) hfx hfy hne]
    simp [disjoint_insert_left,hxm,hym]
  refine ⟨insert f M,add_fresh hM hd,mem_insert_of_mem hme,?_,?_⟩
  · intro g hg
    obtain ⟨hg,hne⟩ := mem_sdiff.mp hg
    rcases mem_insert.mp hg with rfl|h
    · exact hf
    · exact hmg (mem_sdiff.mpr ⟨h,hne⟩)
  intro z hz
  by_cases h : z ∈ rcover M
  · exact cover_mono (subset_insert _ M) h
  rw [hleft z hz h]
  exact mem_biUnion.mpr ⟨f,mem_insert_self _ _,hfx⟩

theorem prove_claim_33 : Audit.A3375.claim_33 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n β ht hn V H hb hs ε _ e he _
  obtain ⟨rfl,hh⟩ := hb
  have he' := (mem_filter.mp he).1
  by_cases h : V \ e.1 ⊆ rdegset V H (V.card-1)
  · have hN : 0 < N := by simpa [ri] using (ht.1 [ri N] (by simp) (ri N) (by simp)).1
    exact .inr (all_outside_full (hN.trans_le hn) hh he' hs h)
  obtain ⟨L,hl,hle,hlg,hlc⟩ := seed_full hh.1 hs h
  obtain ⟨M,hm,hM,hmg,hmax⟩ := saturate_pairs (rtwo_graph hh.1).2 hl
  have hs' : M \ {e} ⊆ rtwo H := by
    intro f hf
    obtain ⟨hf,hne⟩ := mem_sdiff.mp hf
    by_cases hfl : f ∈ L
    · exact hlg (mem_sdiff.mpr ⟨hfl,hne⟩)
    exact hmg (mem_sdiff.mpr ⟨hf,hfl⟩)
  refine .inl ⟨M,?_,hM,hm hle,hs',hlc.trans (cover_mono hm),
    (missing_small hh.1 hs hmax).trans (by decide)⟩
  intro f hf
  by_cases hfe : f = e
  · exact hfe.symm ▸ he'
  exact (mem_filter.mp (hs' (mem_sdiff.mpr ⟨hf,fun h => hfe (mem_singleton.mp h)⟩))).1

open Finset

-- Product measure for independent edge choices, evaluated on individual outcomes.
private noncomputable def edgeWt (G : RH) (p : ℝ) (R : RH) : ℝ :=
  (∏ _e ∈ R, p) * ∏ _e ∈ G \ R, (1-p)

private lemma weight_nonneg {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (G R : RH) :
    0 ≤ edgeWt G p R :=
  mul_nonneg (prod_nonneg (fun _ _ => h)) (prod_nonneg (fun _ _ => sub_nonneg.mpr h'))

private lemma weight_total (G : RH) (p : ℝ) : ∑ R ∈ G.powerset, edgeWt G p R = 1 := by
  unfold edgeWt
  rw [← prod_add (fun _ => p) (fun _ => 1-p)]
  simp

private lemma tilt_product (G X : RH) (p u : ℝ) (hX : X ⊆ G) :
    (∑ R ∈ G.powerset, edgeWt G p R * Real.exp ((R ∩ X).card * u)) =
      (p * Real.exp u + (1-p)) ^ X.card := by
  let x : RE → ℝ := fun e => if e ∈ X then Real.exp u else 1
  calc
    _ = ∏ e ∈ G, (p*x e + (1-p)) := by
      rw [prod_add (fun e => p*x e) (fun _ => 1-p)]
      apply sum_congr rfl
      intro R hR
      have he : ∏ e ∈ R, x e = Real.exp ((R ∩ X).card * u) := by
        unfold x
        rw [prod_ite (fun _ => Real.exp u) (fun _ => 1),prod_const_one,mul_one,prod_const,
          Real.exp_nat_mul,filter_mem_eq_inter]
      unfold edgeWt
      rw [prod_mul_distrib,he]
      ring
    _ = _ := by
      have hf : ∀ e, p*x e + (1-p) =
          if e ∈ X then p*Real.exp u + (1-p) else 1 := by
        intro e
        by_cases he : e ∈ X <;> simp [x,he]
      simp only [hf]
      rw [prod_ite (fun _ => p*Real.exp u + (1-p)) (fun _ => 1),
        prod_const_one,mul_one,prod_const,filter_mem_eq_inter,inter_eq_right.mpr hX]

private lemma tilt_atom {p a : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    p * Real.exp (s*(a/2)) + (1-p) ≤ Real.exp (s*(a/2)*p + a^2/4) := by
  apply (eflAtom4 hp (by linarith : 0 ≤ a/2) le_rfl (by linarith) s hs).trans
  apply Real.exp_le_exp.mpr
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by linarith : 0 < 2*(1-a/2/3))]
  linarith [sq_nonneg a,mul_le_mul_of_nonneg_left hp' (sq_nonneg a),
    mul_le_mul_of_nonneg_left ha' (sq_nonneg a)]

-- Two exponential penalties suffice for the absolute error in a single subset.
private noncomputable def sideCost (X : RH) (p a b s : ℝ) (R : RH) : ℝ :=
  Real.exp (s*(a/2)*((R ∩ X).card - p*X.card) - a^2*b/2)

private noncomputable def edgeCost (X : RH) (p a b : ℝ) (R : RH) : ℝ :=
  sideCost X p a b 1 R + sideCost X p a b (-1) R

private lemma edgeCost_pos (X : RH) (p a b : ℝ) (R : RH) :
    0 < edgeCost X p a b R := add_pos (Real.exp_pos _) (Real.exp_pos _)

private lemma side_expectation {G X : RH} {p a b : ℝ} (hX : X ⊆ G)
    (hc : (X.card:ℝ) ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (∑ R ∈ G.powerset, edgeWt G p R * sideCost X p a b s R) ≤ Real.exp (-(a^2*b/4)) := by
  let u := s*(a/2)
  let v := -(p*X.card*u) - a^2*b/2
  have hv (R : RH) :
      sideCost X p a b s R = Real.exp ((R ∩ X).card * u) * Real.exp v := by
    rw [← Real.exp_add]
    unfold sideCost u v
    congr 1
    ring
  simp only [hv,← mul_assoc,← sum_mul]
  rw [tilt_product _ _ _ _ hX]
  have hu : 0 ≤ p * Real.exp u + (1-p) := add_nonneg
    (mul_nonneg hp (Real.exp_pos _).le) (sub_nonneg.mpr hp')
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hu (tilt_atom hp hp' ha ha' s hs) X.card) (Real.exp_pos v).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  unfold v u
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg a)]

private lemma cost_near {X R : RH} {p a b : ℝ} (ha : 0 < a) (h : edgeCost X p a b R < 1) :
    rnear (R ∩ X).card (p*X.card) (a*b) := by
  have hi (s : ℝ) (hs : sideCost X p a b s R < 1) :
      s*((R ∩ X).card - p*X.card) ≤ a*b := by
    have he := Real.exp_lt_one_iff.mp hs
    apply le_of_mul_le_mul_left _ ha
    linarith
  unfold edgeCost at h
  have hu := hi 1 (by linarith [(show 0 < sideCost X p a b (-1) R from Real.exp_pos _)])
  have hl := hi (-1) (by linarith [(show 0 < sideCost X p a b 1 R from Real.exp_pos _)])
  constructor <;> linarith

private noncomputable def familyCost (L : Finset RH) (p a b : ℝ) (R : RH) : ℝ :=
  ∑ X ∈ L, edgeCost X p a b R

private lemma familyCost_nonneg (L : Finset RH) (p a b : ℝ) (R : RH) :
    0 ≤ familyCost L p a b R := sum_nonneg fun _ _ => (edgeCost_pos _ _ _ _ _).le

private lemma family_bound {G : RH} {L : Finset RH} {p a b : ℝ}
    (hL : ∀ X ∈ L, X ⊆ G ∧ (X.card:ℝ) ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ R ∈ G.powerset, edgeWt G p R * familyCost L p a b R) ≤
      L.card * (2 * Real.exp (-(a^2*b/4))) := by
  unfold familyCost
  simp only [mul_sum]
  rw [sum_comm]
  have hh : ∀ X ∈ L, (∑ R ∈ G.powerset, edgeWt G p R * edgeCost X p a b R) ≤
      2 * Real.exp (-(a^2*b/4)) := by
    intro X hx
    obtain ⟨hs,hc⟩ := hL X hx
    simp only [edgeCost,mul_add,sum_add_distrib,two_mul]
    exact add_le_add (side_expectation hs hc hp hp' ha ha' _ (.inl rfl))
      (side_expectation hs hc hp hp' ha ha' _ (.inr rfl))
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh

private lemma family_near {L : Finset RH} {R : RH} {p a b : ℝ}
    (ha : 0 < a) (h : familyCost L p a b R < 1) :
    ∀ X ∈ L, rnear (R ∩ X).card (p*X.card) (a*b) := by
  intro X hX
  apply cost_near ha
  exact (single_le_sum (f := fun Y => edgeCost Y p a b R)
    (fun _ _ => (edgeCost_pos _ _ _ _ _).le) hX).trans_lt h

private lemma simultaneous {G : RH} {L M : Finset RH} {p a b n m : ℝ}
    (hL : ∀ X ∈ L, X ⊆ G ∧ (X.card:ℝ) ≤ n) (hM : ∀ X ∈ M, X ⊆ G ∧ (X.card:ℝ) ≤ m)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : L.card * (2 * Real.exp (-(a^2*n/4))) + M.card * (2 * Real.exp (-(b^2*m/4))) < 1) :
    ∃ R ⊆ G, (∀ X ∈ L, rnear (R ∩ X).card (p*X.card) (a*n)) ∧
      (∀ X ∈ M, rnear (R ∩ X).card (p*X.card) (b*m)) := by
  have hu : (∑ R ∈ G.powerset, edgeWt G p R * (familyCost L p a n R +
      familyCost M p b m R)) < ∑ R ∈ G.powerset, edgeWt G p R := by
    simp only [weight_total,mul_add,sum_add_distrib]
    exact (add_le_add (family_bound hL hp hp' ha.le ha') (family_bound hM hp hp' hb.le hb')).trans_lt hc
  obtain ⟨R,hR,hc'⟩ := exists_lt_of_sum_lt hu
  have hr : familyCost L p a n R + familyCost M p b m R < 1 :=
    lt_of_not_ge fun he => (not_le.mpr hc') (le_mul_of_one_le_right (weight_nonneg hp hp' G R) he)
  exact ⟨R,mem_powerset.mp hR,
    family_near ha (by linarith [familyCost_nonneg M p b m R]),
    family_near hb (by linarith [familyCost_nonneg L p a n R])⟩

private noncomputable def testScale (x : ℝ) := x^6/1000000

private lemma testScale_ok : rvalid testScale := by
  unfold testScale
  constructor
  · intro x hx hu
    exact ⟨by positivity,by linarith [pow_le_one₀ hx.le hu (n := 6)]⟩
  intro x y hx hxy _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hxy _) (by norm_num)

private lemma test_scale {N n : ℕ} {ξ ε ρ : ℝ}
    (ht : rtiers testScale [[ri N],[ξ,ε,ρ]]) (hn : N ≤ n) :
    0 < ξ ∧ 0 < ρ ∧ (1:ℝ) ≤ n ∧ 1000000 ≤ ξ^6*n := by
  have hN := (ht.1 [ri N] (by simp) (ri N) (by simp)).1
  have hξ := (ht.1 [ξ,ε,ρ] (by simp) ξ (by simp)).1
  have hρ := (ht.1 [ξ,ε,ρ] (by simp) ρ (by simp)).1
  have hc := ht.2
  simp [testScale] at hc
  have hp : 0 < N := by simpa [ri] using hN
  have hp' : 0 < (N:ℝ) := by exact_mod_cast hp
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1/(N:ℝ) ≤ ξ^6/1000000 := hc.1
  exact ⟨hξ,hρ,by exact_mod_cast Nat.succ_le_of_lt (hp.trans_le hn),
    by linarith [(div_le_iff₀ hp').mp hl,mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ ξ^6)]⟩

private lemma test_log {x : ℝ} (h : 1 ≤ x) :
    Real.log x + Real.log x * Real.log x ≤ 20*Real.sqrt x := by
  have hp : 0 < x := by linarith
  have hz := Real.sqrt_pos_of_pos hp
  have h1 := Real.log_le_sub_one_of_pos hz
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hz)
  rw [Real.log_sqrt hp.le] at h1
  rw [Real.log_sqrt hz.le,Real.log_sqrt hp.le] at h2
  have h3 := pow_le_pow_left₀ (Real.log_nonneg h)
    (by linarith : Real.log x ≤ 4*Real.sqrt (Real.sqrt x)) 2
  rw [mul_pow,Real.sq_sqrt hz.le] at h3
  linarith

private lemma test_half {L u v : ℝ} (h : L ≤ 3*Real.exp u) (h' : u+12 ≤ v) :
    L * (2*Real.exp (-v)) < 1/2 := by
  rw [Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_lt_iff₀ (Real.exp_pos v)]
  have ht : 13 ≤ Real.exp (v-u) := by linarith [Real.add_one_le_exp (v-u)]
  have ht' := mul_le_mul_of_nonneg_right ht (Real.exp_pos u).le
  rw [← Real.exp_add,sub_add_cancel] at ht'
  linarith [Real.exp_pos u]

private lemma test_count {ξ : ℝ} {n : ℕ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hn : (1:ℝ) ≤ n) (hc : 1000000 ≤ ξ^6*n) {L M : ℝ}
    (hl : L ≤ n*(2*((n:ℝ) ^ Real.log n) + 1))
    (hm : M ≤ (2:ℝ)^n * 2^n) :
    L * (2 * Real.exp (-(ξ^2*n/4))) + M * (2 * Real.exp (-((ξ^3)^2*(n:ℝ)^2/4))) < 1 := by
  have hp : 0 < (n:ℝ) := by linarith
  have h1 : 1000000 ≤ ξ^4*n := hc.trans (mul_le_mul_of_nonneg_right
     (pow_le_pow_of_le_one hξ.le hξ' (by norm_num : 4 ≤ 6)) hp.le)
  have h2 : 1000 * Real.sqrt n ≤ ξ^2*n := by
    have hsq : (1000*Real.sqrt n)^2 ≤ (ξ^2*n)^2 := by
      rw [mul_pow,Real.sq_sqrt hp.le]
      linarith [mul_le_mul_of_nonneg_right h1 hp.le]
    exact le_of_sq_le_sq hsq (by positivity)
  have h3 : L ≤ 3 * Real.exp (Real.log n + Real.log n * Real.log n) := by
    rw [Real.exp_add,Real.exp_log hp]
    rw [Real.rpow_def_of_pos hp] at hl
    have he : 1 ≤ Real.exp (Real.log n * Real.log n) :=
      Real.one_le_exp_iff.mpr (mul_self_nonneg _)
    linarith [mul_le_mul_of_nonneg_left he hp.le]
  have h4 : M ≤ 3 * Real.exp ((n:ℝ)+(n:ℝ)) := by
    have h2e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2e n
    rw [← Real.exp_nat_mul,mul_one] at h2p
    rw [Real.exp_add]
    have h' := mul_self_le_mul_self (by positivity) h2p
    linarith [mul_self_nonneg (Real.exp n)]
  have h5 := test_half (v := ξ^2*n/4) h3 (by
    linarith [test_log hn,Real.one_le_sqrt.mpr hn])
  have h6 := test_half (v := (ξ^3)^2*(n:ℝ)^2/4) h4 (by
    linarith [mul_le_mul_of_nonneg_right hc hp.le])
  linarith

-- Turn neighbourhood constraints into counts of independently sampled edges.
private def windowEdges (J : RH) (w : ℕ) (Y : RV) : RH :=
  J.filter fun e => w ∈ e.1 ∧ ∃ y ∈ Y, y ≠ w ∧ y ∈ e.1

private lemma window_count {V : RV} {J : RH} (hg : rgraph V J) (w : ℕ) (Y : RV) :
    (windowEdges J w Y).card = (rnbr J w ∩ Y).card := by
  let D := windowEdges J w Y
  have hD := rgraph_sub hg (show D ⊆ J from filter_subset _ _)
  have he : rnbr D w = rnbr J w ∩ Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨hne,e,he,hew,hey⟩ := rnbr_mem.mp hy
      obtain ⟨hj,_,z,hz,hzw,hez⟩ := mem_filter.mp he
      refine mem_inter.mpr ⟨rnbr_mem.mpr ⟨hne,e,hj,hew,hey⟩,?_⟩
      rw [rtwo_mem (hg.2 e hj) hew hey hne.symm,mem_insert,mem_singleton] at hez
      rwa [← hez.resolve_left hzw]
    intro hy
    obtain ⟨hn,hy⟩ := mem_inter.mp hy
    obtain ⟨hne,e,hj,hew,hey⟩ := rnbr_mem.mp hn
    exact rnbr_mem.mpr ⟨hne,e,mem_filter.mpr ⟨hj,hew,y,hy,hne,hey⟩,hew,hey⟩
  rw [← he,rnbr_graph hD]
  unfold rdeg
  exact congrArg card (filter_true_of_mem (fun e h => (mem_filter.mp h).2.1)).symm

private lemma window_inter (R J : RH) (w : ℕ) (Y : RV) :
    R ∩ windowEdges J w Y = windowEdges (R ∩ J) w Y := by
  ext
  simp only [windowEdges,mem_inter,mem_filter,and_assoc]

private lemma window_small {V : RV} {G J : RH} {w : ℕ} (hg : rgraph V G) (hj : J ⊆ G)
    (_hw : w ∈ V) (Y : RV) :
    windowEdges J w Y ⊆ G ∧ ((windowEdges J w Y).card : ℝ) ≤ V.card := by
  refine ⟨(filter_subset _ _).trans hj,?_⟩
  rw [window_count (rgraph_sub hg hj)]
  have hs : rnbr J w ∩ Y ⊆ V := inter_subset_left.trans
    ((rnbr_sub (rgraph_sub hg hj).1.1 w).trans (erase_subset _ _))
  exact_mod_cast card_le_card hs

private def localTests (V : RV) (G J : RH) (F : RF) : Finset RH :=
  V.biUnion fun w =>
    insert (rstarAt G w) ((F.image (windowEdges J w)) ∪
      F.image (fun X => windowEdges J w (V \ X)))

private def globalTests (V : RV) (J : RH) : Finset RH :=
  (V.powerset ×ˢ V.powerset).image fun z => rcut J z.1 z.2

private lemma local_size {V : RV} {G J : RH} {F : RF} (hg : rgraph V G) (hj : J ⊆ G) :
    ∀ X ∈ localTests V G J F, X ⊆ G ∧ (X.card:ℝ) ≤ V.card := by
  intro X hx
  obtain ⟨w,hw,hX⟩ := mem_biUnion.mp hx
  rcases mem_insert.mp hX with rfl|h
  · refine ⟨filter_subset _ _,?_⟩
    exact_mod_cast Nat.le_of_succ_le (rgraph_deg hg hw)
  rcases mem_union.mp h with h|h
  · obtain ⟨Y,_,rfl⟩ := mem_image.mp h
    exact window_small hg hj hw Y
  · obtain ⟨Y,_,rfl⟩ := mem_image.mp h
    exact window_small hg hj hw (V \ Y)

private lemma total_edges {V : RV} {G : RH} (hg : rgraph V G) :
    G.card ≤ V.card^2 := by
  have hs : G ⊆ V.biUnion (rstarAt G) := by
    intro e he
    obtain ⟨w,hw⟩ := card_pos.mp (by rw [hg.2 e he]; decide : 0 < e.1.card)
    exact mem_biUnion.mpr ⟨w,hg.1.1.1 e he hw,mem_filter.mpr ⟨he,hw⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have h : (∑ w ∈ V, (rstarAt G w).card) ≤ ∑ _ ∈ V, V.card :=
    sum_le_sum fun w hw => Nat.le_of_succ_le (rgraph_deg hg hw)
  simpa only [sum_const,smul_eq_mul,sq] using h

private lemma global_size {V : RV} {G J : RH} (hg : rgraph V G) (hj : J ⊆ G) :
    ∀ X ∈ globalTests V J, X ⊆ G ∧ (X.card:ℝ) ≤ (V.card:ℝ)^2 := by
  intro X hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  have hs : rcut J z.1 z.2 ⊆ G := (filter_subset _ _).trans hj
  exact ⟨hs,by exact_mod_cast (card_le_card hs).trans (total_edges hg)⟩

private lemma local_number {V : RV} {G J : RH} {F : RF}
    (hF : (F.card : ℝ) ≤ (V.card:ℝ)^Real.log V.card) :
    ((localTests V G J F).card:ℝ) ≤ V.card*(2*((V.card:ℝ)^Real.log V.card)+1) := by
  have hc : (localTests V G J F).card ≤ V.card*(2*F.card+1) := by
    apply card_biUnion_le.trans
    have hh : V.card*(2*F.card+1) = ∑ _w ∈ V, (2*F.card+1) := by rw [sum_const,smul_eq_mul]
    rw [hh]
    apply sum_le_sum
    intro w _
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have he : ((localTests V G J F).card:ℝ) ≤ V.card*(2*(F.card:ℝ)+1) := by exact_mod_cast hc
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

private lemma global_number (V : RV) (J : RH) :
    ((globalTests V J).card:ℝ) ≤ (2:ℝ)^V.card * 2^V.card := by
  have h : (globalTests V J).card ≤ (V.powerset ×ˢ V.powerset).card := card_image_le
  rw [card_product,card_powerset] at h
  exact_mod_cast h

private lemma good_windows {V : RV} {G J R : RH} {F : RF} {p ξ : ℝ}
    (hg : rgraph V G) (hj : J ⊆ G) (hr : R ⊆ G)
    (hl : ∀ X ∈ localTests V G J F, rnear (R ∩ X).card (p*X.card) (ξ*V.card)) :
    (∀ w ∈ V, rnear (rdeg R w) (p*rdeg G w) (ξ*V.card)) ∧
      rtyp V J (R ∩ J) F p ξ := by
  have hh := rgraph_sub hg hj
  have hh' := rgraph_sub hh (show R ∩ J ⊆ J from inter_subset_right)
  constructor
  · intro w hw
    have hi := hl (rstarAt G w) (mem_biUnion.mpr ⟨w,hw,mem_insert_self _ _⟩)
    have he : R ∩ rstarAt G w = rstarAt (R ∩ G) w := by
      ext
      simp only [rstarAt,mem_inter,mem_filter,and_assoc]
    rw [he,inter_eq_left.mpr hr] at hi
    exact hi
  intro X hx w hw
  have hq (Y : RV) (hy : windowEdges J w Y ∈ localTests V G J F) :
      rnear (rnbr (R ∩ J) w ∩ Y).card (p*(rnbr J w ∩ Y).card) (ξ*V.card) := by
    have ha := hl _ hy
    rw [window_inter,window_count hh',window_count hh] at ha
    exact ha
  constructor
  · exact hq X (mem_biUnion.mpr ⟨w,hw,mem_insert.mpr
      (.inr (mem_union.mpr (.inl (mem_image_of_mem _ hx))))⟩)
  have he (D : RH) (hd : rgraph V D) : rnbr D w ∩ (V \ X) = rnbr D w \ X := by
    ext y
    have hy : rnbr D w ⊆ V := (rnbr_sub hd.1.1 w).trans (erase_subset _ _)
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hy h.1,h.2⟩⟩
  rw [← he _ hh,← he _ hh']
  exact hq (V \ X) (mem_biUnion.mpr ⟨w,hw,mem_insert.mpr
    (.inr (mem_union.mpr (.inr (mem_image_of_mem (fun Y => windowEdges J w (V \ Y)) hx))))⟩)

private lemma good_cuts {V : RV} {J R : RH} {p ξ : ℝ} (hξ : 0 < ξ)
    (hm : ∀ X ∈ globalTests V J, rnear (R ∩ X).card (p*X.card) (ξ^3*(V.card:ℝ)^2)) :
    rup V J (R ∩ J) p ξ ∧ rlow V J (R ∩ J) p ξ := by
  have aux (S T : RV) (h : rcuttest V S T ξ) :
      rnear (rcut J S T ∩ (R ∩ J)).card (p*(rcut J S T).card) (ξ*S.card*T.card) := by
    obtain ⟨hs,ht,_,ha,hb⟩ := h
    have hst : (S,T) ∈ V.powerset ×ˢ V.powerset := mem_product.mpr
      ⟨mem_powerset.mpr hs,mem_powerset.mpr ht⟩
    have hc := hm (rcut J S T) (mem_image.mpr ⟨(S,T),hst,rfl⟩)
    have hq : ξ^3*(V.card:ℝ)^2 ≤ ξ*S.card*T.card := by
      have h0 := mul_le_mul ha hb (by positivity) (Nat.cast_nonneg _)
      linarith [mul_le_mul_of_nonneg_left h0 hξ.le]
    have he : rcut J S T ∩ (R ∩ J) = R ∩ rcut J S T := by
      rw [inter_comm,inter_assoc,inter_eq_right.mpr (show rcut J S T ⊆ J from filter_subset _ _)]
    rw [he]
    exact ⟨(sub_le_sub_left hq _).trans hc.1,hc.2.trans (by linarith)⟩
  exact ⟨fun S T h => (aux S T h).2,fun S T h => (aux S T h).1⟩

theorem prove_claim_42 : Audit.A3375.claim_42 := by
  refine ⟨testScale,testScale_ok,?_⟩
  intro N ξ ε ρ ht hξ' _ hρ' V H hH hn F _ hF G
  let J := rstar V G ε
  have hg : rgraph V G := rtwo_graph hH.1
  have hj : J ⊆ G := filter_subset _ _
  obtain ⟨hξ,hρ,h1,hc⟩ := test_scale ht hn
  have ht' := test_count hξ hξ'.le h1 hc (local_number (G := G) (J := J) hF) (global_number V J)
  obtain ⟨R,hR,hl,hm⟩ := simultaneous (local_size (F := F) hg hj) (global_size hg hj)
    hρ.le hρ'.le hξ hξ'.le (by positivity : 0 < ξ^3) (pow_le_one₀ hξ.le hξ'.le) ht'
  obtain ⟨hd,htyp⟩ := good_windows hg hj hR hl
  obtain ⟨hu,hd'⟩ := good_cuts hξ hm
  have ha : rabs V G (R ∩ J) F ρ ξ ξ ε := ⟨inter_subset_right,htyp,hu⟩
  exact ⟨R,hR,ha,hd',hR,hd,ha⟩

end Sub.S8345
