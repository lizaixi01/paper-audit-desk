import Mathlib
import Audit.A4784
import Audit.A4784s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4860

open SimpleGraph
open scoped Classical

lemma pairs_edge {n : ℕ} {e : Fin n × Fin n} (he : e ∈ Audit.A4784.pairs (Fin n)) :
    s(e.1, e.2) ∈ (completeGraph (Fin n)).edgeSet := by
  have hlt : e.1 < e.2 := by
    simpa [Audit.A4784.pairs] using he
  change (completeGraph (Fin n)).Adj e.1 e.2
  simpa [completeGraph] using ne_of_lt hlt

noncomputable def blueOf {n : ℕ}
    (c : (completeGraph (Fin n)).edgeSet → Bool) (col : Bool) : Finset (Fin n × Fin n) :=
  ((Audit.A4784.pairs (Fin n)).attach.filter fun e =>
      c ⟨s(e.1.1, e.1.2), pairs_edge e.2⟩ = col).image Subtype.val

lemma mem_blueOf {n : ℕ}
    (c : (completeGraph (Fin n)).edgeSet → Bool) (col : Bool) (e : Fin n × Fin n) :
    e ∈ blueOf c col ↔
      ∃ he : e ∈ Audit.A4784.pairs (Fin n),
        c ⟨s(e.1, e.2), pairs_edge he⟩ = col := by
  classical
  constructor
  · intro h
    rw [blueOf, Finset.mem_image] at h
    rcases h with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    exact ⟨x.2, hx.2⟩
  · intro h
    rcases h with ⟨he, hc⟩
    rw [blueOf, Finset.mem_image]
    refine ⟨⟨e, he⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_attach _ _, hc⟩

lemma blueOf_subset {n : ℕ}
    (c : (completeGraph (Fin n)).edgeSet → Bool) (col : Bool) :
    blueOf c col ⊆ Audit.A4784.pairs (Fin n) := by
  intro e he
  exact ((mem_blueOf c col e).1 he).choose

lemma linked_blueOf {n : ℕ}
    (c : (completeGraph (Fin n)).edgeSet → Bool) (col : Bool) (x y : Fin n) :
    Audit.A4784.linked (blueOf c col) x y ↔
      ∃ h : (completeGraph (Fin n)).Adj x y, c ⟨s(x, y), h⟩ = col := by
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨he, hc⟩ := (mem_blueOf c col (x, y)).1 h
      have hadj : (completeGraph (Fin n)).Adj x y := pairs_edge he
      refine ⟨hadj, ?_⟩
      have : (⟨s(x, y), pairs_edge he⟩ : (completeGraph (Fin n)).edgeSet) = ⟨s(x, y), hadj⟩ := rfl
      simpa using hc
    · obtain ⟨he, hc⟩ := (mem_blueOf c col (y, x)).1 h
      have hadj : (completeGraph (Fin n)).Adj x y := by
        have := pairs_edge he
        change (completeGraph (Fin n)).Adj y x at this
        exact this.symm
      refine ⟨hadj, ?_⟩
      have heq : (⟨s(y, x), pairs_edge he⟩ : (completeGraph (Fin n)).edgeSet) = ⟨s(x, y), hadj⟩ := by
        apply Subtype.ext
        exact Sym2.eq_swap
      simpa [heq] using hc
  · intro h
    rcases h with ⟨hadj, hc⟩
    have hne : x ≠ y := (completeGraph (Fin n)).ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · left
      apply (mem_blueOf c col (x, y)).2
      have he : (x, y) ∈ Audit.A4784.pairs (Fin n) := by
        simp [Audit.A4784.pairs, hlt]
      refine ⟨he, ?_⟩
      have : (⟨s(x, y), pairs_edge he⟩ : (completeGraph (Fin n)).edgeSet) = ⟨s(x, y), hadj⟩ := rfl
      simpa using hc
    · right
      apply (mem_blueOf c col (y, x)).2
      have he : (y, x) ∈ Audit.A4784.pairs (Fin n) := by
        simp [Audit.A4784.pairs, hlt]
      refine ⟨he, ?_⟩
      have heq : (⟨s(y, x), pairs_edge he⟩ : (completeGraph (Fin n)).edgeSet) = ⟨s(x, y), hadj⟩ := by
        apply Subtype.ext
        exact Sym2.eq_swap
      simpa [heq] using hc

lemma blueOf_compl {n : ℕ}
    (c : (completeGraph (Fin n)).edgeSet → Bool) :
    Audit.A4784.pairs (Fin n) \ blueOf c true = blueOf c false := by
  ext e
  constructor
  · intro he
    rw [Finset.mem_sdiff] at he
    obtain ⟨hp, hnb⟩ := he
    have hlt : e.1 < e.2 := by simpa [Audit.A4784.pairs] using hp
    have edge := pairs_edge hp
    cases hc : c ⟨s(e.1, e.2), edge⟩
    · exact (mem_blueOf c false e).2 ⟨hp, hc⟩
    · exact (hnb ((mem_blueOf c true e).2 ⟨hp, hc⟩)).elim
  · intro he
    obtain ⟨hp, hc⟩ := (mem_blueOf c false e).1 he
    rw [Finset.mem_sdiff]
    refine ⟨hp, ?_⟩
    intro ht
    obtain ⟨_, ht⟩ := (mem_blueOf c true e).1 ht
    simp [hc] at ht

lemma path_of_copy {N n : ℕ}
    (c : (completeGraph (Fin N)).edgeSet → Bool) (col : Bool)
    (f : (pathGraph n).Copy (completeGraph (Fin N)))
    (mono : ∀ e : (pathGraph n).edgeSet, c (f.mapEdgeSet e) = col) :
    Audit.A4784.pathOn (Audit.A4784.linked (blueOf c col)) n := by
  refine ⟨List.ofFn f, List.nodup_ofFn.mpr f.injective, ?_, List.length_ofFn⟩
  rw [List.isChain_ofFn]
  intro i hi
  have hadjP : (pathGraph n).Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ := by
    rw [pathGraph_adj]
    left
    simp
  let e : (pathGraph n).edgeSet := ⟨s(⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩), hadjP⟩
  have hcol := mono e
  have himg : (f.mapEdgeSet e).1 = s(f ⟨i, Nat.lt_of_succ_lt hi⟩, f ⟨i + 1, hi⟩) := by
    simp [e, Copy.mapEdgeSet]
  have hadjG : (completeGraph (Fin N)).Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) := by
    exact f.toHom.map_adj hadjP
  have : Audit.A4784.linked (blueOf c col) (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) := by
    rw [linked_blueOf]
    refine ⟨hadjG, ?_⟩
    -- hcol says c of mapped edge = col
    have heq : f.mapEdgeSet e = ⟨s(f ⟨i, Nat.lt_of_succ_lt hi⟩, f ⟨i + 1, hi⟩), hadjG⟩ := by
      apply Subtype.ext
      change Sym2.map f e.1 = _
      simp [e]
    simpa [heq] using hcol
  exact this


lemma nodup_get_inj {α : Type*} {l : List α} (h : l.Nodup) :
    Function.Injective l.get :=
  (List.nodup_iff_injective_get).1 h

lemma copy_of_path {N n : ℕ}
    (c : (completeGraph (Fin N)).edgeSet → Bool) (col : Bool)
    (h : Audit.A4784.pathOn (Audit.A4784.linked (blueOf c col)) n) :
    ∃ f : (pathGraph n).Copy (completeGraph (Fin N)),
      ∀ e : (pathGraph n).edgeSet, c (f.mapEdgeSet e) = col := by
  obtain ⟨l, hnd, hch, hlen⟩ := h
  let f : Fin n → Fin N := fun i => l.get ⟨i.1, by simp [hlen]⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hg : (⟨i.1, by simp [hlen]⟩ : Fin l.length) = ⟨j.1, by simp [hlen]⟩ :=
      nodup_get_inj hnd hij
    exact Fin.ext (congrArg (fun x : Fin l.length => x.val) hg)
  have step : ∀ (i : ℕ) (hi : i + 1 < n),
      Audit.A4784.linked (blueOf c col) (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi
    have hchain := (List.isChain_iff_getElem (R := Audit.A4784.linked (blueOf c col))).1 hch
    have hi' : i + 1 < l.length := by simpa [hlen] using hi
    have := hchain i hi'
    simpa [f, List.get_eq_getElem] using this
  have linked_of_adj : ∀ ⦃a b : Fin n⦄, (pathGraph n).Adj a b →
      Audit.A4784.linked (blueOf c col) (f a) (f b) := by
    intro a b hab
    have hrel : a.val + 1 = b.val ∨ b.val + 1 = a.val := pathGraph_adj.1 hab
    rcases hrel with h | h
    · have hi : a.val + 1 < n := by omega
      have hs := step a.val hi
      have ha : (⟨a.val, Nat.lt_of_succ_lt hi⟩ : Fin n) = a := Fin.ext rfl
      have hb : (⟨a.val + 1, hi⟩ : Fin n) = b := Fin.ext h
      simpa [ha, hb] using hs
    · have hi : b.val + 1 < n := by omega
      have hs := step b.val hi
      have hb : (⟨b.val, Nat.lt_of_succ_lt hi⟩ : Fin n) = b := Fin.ext rfl
      have ha : (⟨b.val + 1, hi⟩ : Fin n) = a := Fin.ext h
      have symm := Audit.A4784.linked_swap hs
      simpa [ha, hb] using symm
  let hom : pathGraph n →g completeGraph (Fin N) :=
    { toFun := f
      map_rel' := by
        intro a b hab
        exact ((linked_blueOf c col (f a) (f b)).1 (linked_of_adj hab)).1 }
  let cp : (pathGraph n).Copy (completeGraph (Fin N)) := ⟨hom, hinj⟩
  refine ⟨cp, ?_⟩
  intro e
  rcases e with ⟨ev, hev⟩
  induction ev using Sym2.ind with
  | _ u v =>
    have hadjP : (pathGraph n).Adj u v := hev
    obtain ⟨hadjG, hc⟩ := (linked_blueOf c col (f u) (f v)).1 (linked_of_adj hadjP)
    have heq : cp.mapEdgeSet ⟨s(u, v), hev⟩ = ⟨s(f u, f v), hadjG⟩ := by
      apply Subtype.ext
      change Sym2.map f s(u, v) = s(f u, f v)
      simp
    simpa [heq] using hc


lemma mem_pairs_of_lt {N : ℕ} {x y : Fin N} (h : x < y) :
    (x, y) ∈ Audit.A4784.pairs (Fin N) := by
  simp [Audit.A4784.pairs, h]

noncomputable def colorOf {N : ℕ} (blue : Finset (Fin N × Fin N)) :
    (completeGraph (Fin N)).edgeSet → Bool :=
  fun e => @decide (∃ x y : Fin N, e.1 = s(x, y) ∧ Audit.A4784.linked blue x y) (Classical.propDecidable _)

lemma colorOf_eq_true {N : ℕ} (blue : Finset (Fin N × Fin N))
    (e : (completeGraph (Fin N)).edgeSet) {x y : Fin N}
    (he : e.1 = s(x, y)) :
    colorOf blue e = true ↔ Audit.A4784.linked blue x y := by
  classical
  constructor
  · intro hc
    have : ∃ x' y' : Fin N, e.1 = s(x', y') ∧ Audit.A4784.linked blue x' y' := by
      simpa [colorOf] using hc
    obtain ⟨x', y', he', hl⟩ := this
    have hs : s(x, y) = s(x', y') := he.symm.trans he'
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl
    · exact Audit.A4784.linked_swap hl
  · intro hl
    have : ∃ x' y' : Fin N, e.1 = s(x', y') ∧ Audit.A4784.linked blue x' y' :=
      ⟨x, y, he, hl⟩
    simpa [colorOf] using this

lemma linked_blueOf_colorOf {N : ℕ} {blue : Finset (Fin N × Fin N)}
    (hb : blue ⊆ Audit.A4784.pairs (Fin N)) (x y : Fin N) :
    Audit.A4784.linked (blueOf (colorOf blue) true) x y ↔
      Audit.A4784.linked blue x y := by
  constructor
  · intro h
    obtain ⟨hadj, hc⟩ := (linked_blueOf (colorOf blue) true x y).1 h
    exact (colorOf_eq_true blue ⟨s(x, y), hadj⟩ rfl).1 hc
  · intro h
    have hne : x ≠ y := by
      intro eq
      subst eq
      rcases h with h | h
      · have : x < x := (by simpa [Audit.A4784.pairs] using hb h)
        exact lt_irrefl _ this
      · have : x < x := (by simpa [Audit.A4784.pairs] using hb h)
        exact lt_irrefl _ this
    have hadj : (completeGraph (Fin N)).Adj x y := by
      simpa [completeGraph] using hne
    apply (linked_blueOf (colorOf blue) true x y).2
    refine ⟨hadj, ?_⟩
    exact (colorOf_eq_true blue ⟨s(x, y), hadj⟩ rfl).2 h

lemma linked_compl_colorOf {N : ℕ} {blue : Finset (Fin N × Fin N)}
    (hb : blue ⊆ Audit.A4784.pairs (Fin N)) (x y : Fin N) :
    Audit.A4784.linked (blueOf (colorOf blue) false) x y ↔
      Audit.A4784.linked (Audit.A4784.pairs (Fin N) \ blue) x y := by
  constructor
  · intro h
    obtain ⟨hadj, hc⟩ := (linked_blueOf (colorOf blue) false x y).1 h
    have hne : x ≠ y := (completeGraph (Fin N)).ne_of_adj hadj
    have hnblue : ¬ Audit.A4784.linked blue x y := by
      intro hl
      have ht := (colorOf_eq_true blue ⟨s(x, y), hadj⟩ rfl).2 hl
      simp [hc] at ht
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · left
      refine Finset.mem_sdiff.mpr ⟨mem_pairs_of_lt hlt, ?_⟩
      intro hx
      exact hnblue (Or.inl hx)
    · right
      refine Finset.mem_sdiff.mpr ⟨mem_pairs_of_lt hlt, ?_⟩
      intro hy
      exact hnblue (Or.inr hy)
  · intro h
    have hne : x ≠ y := by
      rcases h with h | h
      · have hlt : x < y := by simpa [Audit.A4784.pairs] using (Finset.mem_sdiff.mp h).1
        exact ne_of_lt hlt
      · have hlt : y < x := by simpa [Audit.A4784.pairs] using (Finset.mem_sdiff.mp h).1
        exact ne_of_gt hlt
    have hadj : (completeGraph (Fin N)).Adj x y := by simpa [completeGraph] using hne
    have hnblue : ¬ Audit.A4784.linked blue x y := by
      intro hl
      rcases h with h | h
      · have hbnot := (Finset.mem_sdiff.mp h).2
        rcases hl with hl | hl
        · exact hbnot hl
        · -- (y,x) in blue, but blue ⊆ pairs so y < x, while (x,y) in pairs so x < y
          have hxy : x < y := by simpa [Audit.A4784.pairs] using (Finset.mem_sdiff.mp h).1
          have hyx : y < x := by simpa [Audit.A4784.pairs] using hb hl
          exact lt_asymm hxy hyx
      · have hbnot := (Finset.mem_sdiff.mp h).2
        rcases hl with hl | hl
        · have hyx : y < x := by simpa [Audit.A4784.pairs] using (Finset.mem_sdiff.mp h).1
          have hxy : x < y := by simpa [Audit.A4784.pairs] using hb hl
          exact lt_asymm hyx hxy
        · exact hbnot hl
    apply (linked_blueOf (colorOf blue) false x y).2
    refine ⟨hadj, ?_⟩
    cases hc : colorOf blue ⟨s(x, y), hadj⟩
    · rfl
    · exact (hnblue ((colorOf_eq_true blue ⟨s(x, y), hadj⟩ rfl).1 hc)).elim

lemma pathOn_congr {V : Type} {R S : V → V → Prop} (h : ∀ x y, R x y ↔ S x y) (n : ℕ) :
    Audit.A4784.pathOn R n ↔ Audit.A4784.pathOn S n := by
  constructor
  · rintro ⟨l, nd, ch, len⟩
    refine ⟨l, nd, ?_, len⟩
    exact ch.imp fun a b hab => (h a b).1 hab
  · rintro ⟨l, nd, ch, len⟩
    refine ⟨l, nd, ?_, len⟩
    exact ch.imp fun a b hab => (h a b).2 hab



lemma sdiff_instances {N : ℕ} (a b : Finset (Fin N × Fin N)) :
    @SDiff.sdiff _ (@Finset.instSDiff _ fun x y => Classical.propDecidable (x = y)) a b =
    @SDiff.sdiff _ (@Finset.instSDiff _ instDecidableEqProd) a b := by
  apply Finset.ext
  intro e
  simp [Finset.mem_sdiff]


lemma linked_congr_mem {V : Type} {g g' : Finset (V × V)}
    (h : ∀ e, e ∈ g ↔ e ∈ g') (x y : V) :
    Audit.A4784.linked g x y ↔ Audit.A4784.linked g' x y := by
  simp only [Audit.A4784.linked]
  rw [h, h]

theorem solution : Audit.A4784.claim_9 ↔ Audit.A4784s9.claim_1 := by
  constructor
  · intro h n c
    have hb : blueOf c true ⊆ Audit.A4784.pairs (Fin (2 * n)) := blueOf_subset c true
    rcases h n (blueOf c true) hb with hp | hp
    · obtain ⟨f, hf⟩ := copy_of_path c true hp
      exact ⟨f, true, hf⟩
    · have hp' : Audit.A4784.pathOn (Audit.A4784.linked (blueOf c false)) n := by
        let sdC := @SDiff.sdiff (Finset (Fin (2 * n) × Fin (2 * n)))
          (@Finset.instSDiff _ fun a b =>
            @instDecidableEqProd _ _ (fun x y => Classical.propDecidable (x = y))
              (fun x y => Classical.propDecidable (x = y)) a b)
        let sdL := @SDiff.sdiff (Finset (Fin (2 * n) × Fin (2 * n)))
          (@Finset.instSDiff _ fun a b =>
            @instDecidableEqProd _ _ (instDecidableEqFin (2 * n)) (instDecidableEqFin (2 * n)) a b)
        have hmem : ∀ e : Fin (2 * n) × Fin (2 * n),
            e ∈ sdC (Audit.A4784.pairs (Fin (2 * n))) (blueOf c true) ↔ e ∈ blueOf c false := by
          intro e
          have hclass : e ∈ sdC (Audit.A4784.pairs (Fin (2 * n))) (blueOf c true) ↔
              e ∈ Audit.A4784.pairs (Fin (2 * n)) ∧ e ∉ blueOf c true := by
            simp [sdC, Finset.mem_sdiff]
          have hloc : e ∈ blueOf c false ↔
              e ∈ Audit.A4784.pairs (Fin (2 * n)) ∧ e ∉ blueOf c true := by
            rw [← blueOf_compl c]
            simp [Finset.mem_sdiff]
          exact hclass.trans hloc.symm
        have hmemL : ∀ e : Fin (2 * n) × Fin (2 * n),
            e ∈ sdL (Audit.A4784.pairs (Fin (2 * n))) (blueOf c true) ↔ e ∈ blueOf c false := by
          intro e
          have hloc : e ∈ sdL (Audit.A4784.pairs (Fin (2 * n))) (blueOf c true) ↔
              e ∈ Audit.A4784.pairs (Fin (2 * n)) ∧ e ∉ blueOf c true := by
            simp [sdL, Finset.mem_sdiff]
          have hblue : e ∈ blueOf c false ↔
              e ∈ Audit.A4784.pairs (Fin (2 * n)) ∧ e ∉ blueOf c true := by
            rw [← blueOf_compl c]
            simp [Finset.mem_sdiff]
          exact hloc.trans hblue.symm
        have hmemC : ∀ e : Fin (2 * n) × Fin (2 * n),
            e ∈ sdC (Audit.A4784.pairs (Fin (2 * n))) (blueOf c true) ↔ e ∈ blueOf c false := by
          intro e
          have hcl : e ∈ sdC (Audit.A4784.pairs (Fin (2 * n))) (blueOf c true) ↔
              e ∈ Audit.A4784.pairs (Fin (2 * n)) ∧ e ∉ blueOf c true := by
            simp [sdC, Finset.mem_sdiff]
          have hblue : e ∈ blueOf c false ↔
              e ∈ Audit.A4784.pairs (Fin (2 * n)) ∧ e ∉ blueOf c true := by
            rw [← blueOf_compl c]
            simp [Finset.mem_sdiff]
          exact hcl.trans hblue.symm
        have hpC : Audit.A4784.pathOn
            (Audit.A4784.linked (sdC (Audit.A4784.pairs (Fin (2 * n))) (blueOf c true))) n := hp
        exact (pathOn_congr (linked_congr_mem hmemC) n).1 hpC
      obtain ⟨f, hf⟩ := copy_of_path c false hp'
      exact ⟨f, false, hf⟩
  · intro h n blue hb
    let c := colorOf blue
    obtain ⟨f, col, hf⟩ := h n c
    have hp := path_of_copy c col f hf
    cases col
    · right
      have hp2 := (pathOn_congr (linked_compl_colorOf hb) n).1 hp
      let sdC := @SDiff.sdiff (Finset (Fin (2 * n) × Fin (2 * n)))
        (@Finset.instSDiff _ fun a b =>
          @instDecidableEqProd _ _ (fun x y => Classical.propDecidable (x = y))
            (fun x y => Classical.propDecidable (x = y)) a b)
      let sdL := @SDiff.sdiff (Finset (Fin (2 * n) × Fin (2 * n)))
        (@Finset.instSDiff _ fun a b =>
          @instDecidableEqProd _ _ (instDecidableEqFin (2 * n)) (instDecidableEqFin (2 * n)) a b)
      have hmem : ∀ e : Fin (2 * n) × Fin (2 * n),
          e ∈ sdL (Audit.A4784.pairs (Fin (2 * n))) blue ↔
          e ∈ sdC (Audit.A4784.pairs (Fin (2 * n))) blue := by
        intro e
        simp [sdC, sdL, Finset.mem_sdiff]
      have hmem2 : ∀ e : Fin (2 * n) × Fin (2 * n),
          e ∈ sdL (Audit.A4784.pairs (Fin (2 * n))) blue ↔
          e ∈ sdC (Audit.A4784.pairs (Fin (2 * n))) blue := by
        intro e
        simp [sdC, sdL, Finset.mem_sdiff]
      have hpL : Audit.A4784.pathOn
          (Audit.A4784.linked (sdL (Audit.A4784.pairs (Fin (2 * n))) blue)) n := hp2
      have hpC := (pathOn_congr (linked_congr_mem hmem2) n).1 hpL
      have hgoal : Audit.A4784.pathOn
          (Audit.A4784.linked (sdC (Audit.A4784.pairs (Fin (2 * n))) blue)) n := hpC
      exact hgoal
    · left
      exact (pathOn_congr (linked_blueOf_colorOf hb) n).1 hp

end Sub.S4860
