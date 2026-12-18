import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7282

open Finset SimpleGraph Sym2

/-! ## Definitions -/

/-- A rainbow triangle in an edge-coloured graph. -/
def paRainbow {V : Type*} (G : SimpleGraph V) (col : Sym2 V → ℕ) : Prop :=
  ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
    col (s(a,b)) ≠ col (s(b,c)) ∧ col (s(b,c)) ≠ col (s(a,c)) ∧
    col (s(a,b)) ≠ col (s(a,c))

/-- Number of edges. -/
noncomputable def paEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

/-- Degree of a vertex. -/
noncomputable def paDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- The set of colours appearing on the edges. -/
noncomputable def paColors {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) : Finset ℕ := by
  classical
  exact G.edgeFinset.image col

/-- Number of colours used on the edges. -/
noncomputable def paColorCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) : ℕ :=
  (paColors G col).card

/-- Colour degree of a vertex. -/
noncomputable def paColorDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (v : V) : ℕ := by
  classical
  exact ((G.incidenceFinset v).image col).card

/-- Edges of a fixed colour. -/
noncomputable def paColorClass {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (s : ℕ) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => col e = s)

/-- Vertices saturating a colour: every edge of that colour is incident with the vertex. -/
noncomputable def paSatVerts {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (s : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∀ e ∈ paColorClass G col s, v ∈ e)

/-- The number of colours saturated by a vertex. -/
noncomputable def paSatCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (v : V) : ℕ := by
  classical
  exact (paColors G col |>.filter (fun s => v ∈ paSatVerts G col s)).card

lemma mem_paColors {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (c : ℕ) :
    c ∈ paColors G col ↔ (paColorClass G col c).Nonempty := by
  classical
  constructor
  · intro hc
    rw [paColors] at hc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨e, by simp [paColorClass, he]⟩
  · rintro ⟨e, he⟩
    have he' : e ∈ G.edgeFinset ∧ col e = c := by
      simpa [paColorClass] using he
    rw [paColors]
    exact Finset.mem_image.2 ⟨e, he'.1, he'.2⟩

lemma mem_paSatVerts {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (s : ℕ) (v : V) :
    v ∈ paSatVerts G col s ↔ ∀ e ∈ paColorClass G col s, v ∈ e := by
  classical
  simp [paSatVerts]

/-- A colouring is proper if every colour class has at most one edge. -/
def paProper {V : Type*} [Fintype V] (G : SimpleGraph V) (col : Sym2 V → ℕ) : Prop :=
  ∀ s, (paColorClass G col s).card ≤ 1

lemma paSatVerts_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) (s : ℕ)
    (hs : (paColorClass G col s).Nonempty) :
    (paSatVerts G col s).card ≤ 2 := by
  classical
  obtain ⟨e, he⟩ := hs
  have he' : e ∈ G.edgeFinset ∧ col e = s := by
    simpa [paColorClass] using he
  have hdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset he'.1
  have hsub : paSatVerts G col s ⊆ e.toFinset := by
    intro v hv
    rw [Sym2.mem_toFinset]
    have hv' : ∀ e' ∈ paColorClass G col s, v ∈ e' := (mem_paSatVerts G col s v).1 hv
    exact hv' e he
  calc (paSatVerts G col s).card ≤ e.toFinset.card := Finset.card_le_card hsub
    _ = 2 := Sym2.card_toFinset_of_not_isDiag e hdiag

lemma paSatVerts_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) (s : ℕ)
    (hne : ∃ e1 ∈ paColorClass G col s, ∃ e2 ∈ paColorClass G col s, e1 ≠ e2) :
    (paSatVerts G col s).card ≤ 1 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 h
  have hv' : ∀ e ∈ paColorClass G col s, v ∈ e := (mem_paSatVerts G col s v).1 hv
  have hw' : ∀ e ∈ paColorClass G col s, w ∈ e := (mem_paSatVerts G col s w).1 hw
  obtain ⟨e1, he1, e2, he2, h12⟩ := hne
  have h1 : e1 = s(v,w) := (Sym2.mem_and_mem_iff hvw).1 ⟨hv' e1 he1, hw' e1 he1⟩
  have h2 : e2 = s(v,w) := (Sym2.mem_and_mem_iff hvw).1 ⟨hv' e2 he2, hw' e2 he2⟩
  exact h12 (h1.trans h2.symm)

lemma paSatCount_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) :
    (∑ v : V, paSatCount G col v) =
      ∑ s ∈ paColors G col, (paSatVerts G col s).card := by
  classical
  calc
    (∑ v : V, paSatCount G col v)
        = ∑ v : V, ∑ s ∈ paColors G col,
            (if v ∈ paSatVerts G col s then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro v _
          rw [paSatCount, Finset.sum_boole]
          simp
          congr 1
          ext s
          simp
    _ = ∑ s ∈ paColors G col, ∑ v : V,
            (if v ∈ paSatVerts G col s then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ s ∈ paColors G col, (paSatVerts G col s).card := by
          refine Finset.sum_congr rfl ?_
          intro s _
          rw [Finset.sum_boole]
          simp

/-! ## Induced subgraphs -/

/-- The colouring induced on an induced subgraph. -/
def paInduceCol {V : Type*} (s : Set V) (col : Sym2 V → ℕ) :
    Sym2 s → ℕ :=
  fun e => col (Sym2.map (Subtype.val : s → V) e)

lemma mem_paColorClass_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (s : ℕ) (e : Sym2 V) :
    e ∈ paColorClass G col s ↔ e ∈ G.edgeSet ∧ col e = s := by
  classical
  simp [paColorClass, SimpleGraph.mem_edgeFinset]

lemma mem_paColors_iff_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (c : ℕ) :
    c ∈ paColors G col ↔ ∃ e ∈ G.edgeSet, col e = c := by
  classical
  rw [paColors]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (SimpleGraph.mem_edgeFinset).1 he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (SimpleGraph.mem_edgeFinset).2 he, rfl⟩

lemma paEdgeCount_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    paEdgeCount G = G.edgeFinset.card := by
  classical
  rw [paEdgeCount]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

lemma paColors_induce_compl_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) (v : V) (c : ℕ) :
    c ∈ paColors (G.induce ({v}ᶜ : Set V)) (paInduceCol ({v}ᶜ : Set V) col)
      ↔ c ∈ paColors G col ∧ v ∉ paSatVerts G col c := by
  classical
  rw [mem_paColors_iff_edge]
  constructor
  · rintro ⟨e, he, hcol⟩
    have he' : Sym2.map (Subtype.val : ↥({v}ᶜ : Set V) → V) e ∈ G.edgeSet := by
      rwa [SimpleGraph.edgeSet_induce] at he
    have hv : v ∉ Sym2.map (Subtype.val : ↥({v}ᶜ : Set V) → V) e := by
      rw [Sym2.mem_map]
      rintro ⟨a, ha, hval⟩
      exact a.property hval
    constructor
    · exact (mem_paColors_iff_edge G col c).2 ⟨_, he', hcol⟩
    · intro hsat
      have hclass : Sym2.map (Subtype.val : ↥({v}ᶜ : Set V) → V) e ∈
          paColorClass G col c := by
        rw [mem_paColorClass_iff]
        exact ⟨he', hcol⟩
      exact hv ((mem_paSatVerts G col c v).1 hsat _ hclass)
  · rintro ⟨hc, hv⟩
    have hex : ∃ e ∈ paColorClass G col c, v ∉ e := by
      by_contra h
      push_neg at h
      apply hv
      rw [mem_paSatVerts]
      intro e he
      exact h e he
    obtain ⟨e', he'c, hve'⟩ := hex
    have he' : e' ∈ G.edgeSet := ((mem_paColorClass_iff G col c e').1 he'c).1
    have hcol' : col e' = c := ((mem_paColorClass_iff G col c e').1 he'c).2
    have hpre : ∃ eH : Sym2 ↥({v}ᶜ : Set V),
        Sym2.map (Subtype.val : ↥({v}ᶜ : Set V) → V) eH = e' := by
      revert he' hve' hcol'
      refine e'.ind ?_
      intro a b hv hEdge hcol
      have ha : a ≠ v := by
        intro h
        apply hv
        simp [h]
      have hb : b ≠ v := by
        intro h
        apply hv
        simp [h]
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
      simp
    obtain ⟨eH, heH⟩ := hpre
    refine ⟨eH, ?_, ?_⟩
    · rw [SimpleGraph.edgeSet_induce, Set.mem_preimage, heH]
      exact he'
    · simp [paInduceCol, heH, hcol']

lemma paColorCount_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) (v : V) :
    paColorCount (G.induce ({v}ᶜ : Set V)) (paInduceCol ({v}ᶜ : Set V) col)
      = paColorCount G col - paSatCount G col v := by
  classical
  have hset : paColors (G.induce ({v}ᶜ : Set V)) (paInduceCol ({v}ᶜ : Set V) col)
      = (paColors G col).filter (fun c => v ∉ paSatVerts G col c) := by
    ext c
    rw [Finset.mem_filter]
    exact paColors_induce_compl_mem G col v c
  have hcard : paColorCount (G.induce ({v}ᶜ : Set V))
        (paInduceCol ({v}ᶜ : Set V) col)
      = (paColors (G.induce ({v}ᶜ : Set V)) (paInduceCol ({v}ᶜ : Set V) col)).card := rfl
  have hcolor : paColorCount G col = (paColors G col).card := rfl
  rw [hcard, hset, hcolor]
  have h1 := Finset.card_filter_add_card_filter_not (s := paColors G col)
    (p := fun c => v ∈ paSatVerts G col c)
  have h2 : paSatCount G col v =
      ((paColors G col).filter (fun c => v ∈ paSatVerts G col c)).card := by
    rw [paSatCount]
    congr 1
    ext c
    simp
  rw [h2]
  omega

lemma paEdgeCount_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    paEdgeCount (G.induce ({v}ᶜ : Set V)) = paEdgeCount G - paDegree G v := by
  classical
  rw [paEdgeCount_eq_card, paEdgeCount_eq_card, paDegree, SimpleGraph.ncard_neighborSet]
  rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
      SimpleGraph.card_edgeFinset_deleteIncidenceSet]

lemma paDegree_sum_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, paDegree G v) = 2 * paEdgeCount G := by
  classical
  rw [paEdgeCount_eq_card]
  have h : ∀ v, paDegree G v = G.degree v := by
    intro v
    rw [paDegree, SimpleGraph.ncard_neighborSet]
  simp_rw [h]
  exact G.sum_degrees_eq_twice_card_edges

lemma paDegree_le_edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : paDegree G v ≤ paEdgeCount G := by
  classical
  rw [paDegree, paEdgeCount_eq_card, SimpleGraph.ncard_neighborSet,
    ← SimpleGraph.card_incidenceFinset_eq_degree]
  exact Finset.card_le_card (G.incidenceFinset_subset v)

lemma paSatCount_le_colorCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : Sym2 V → ℕ) (v : V) : paSatCount G col v ≤ paColorCount G col := by
  classical
  rw [paSatCount, paColorCount]
  exact Finset.card_filter_le _ _

lemma paColorCount_le_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : Sym2 V → ℕ) :
    paColorCount G col ≤ paEdgeCount G := by
  classical
  have hcol : paColors G col = G.edgeFinset.image col := by
    ext c
    simp only [paColors, Finset.mem_image, SimpleGraph.mem_edgeFinset]
  rw [paColorCount, hcol, paEdgeCount_eq_card]
  exact Finset.card_image_le

lemma paEdgeCount_le_of_cliqueFree_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    paEdgeCount G ≤ Fintype.card V ^ 2 / 4 := by
  classical
  rw [paEdgeCount_eq_card]
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (G := G) (r := 2) (by simpa using hcf)
  simpa [SimpleGraph.turanNumber_two] using h

lemma paCliqueFree_of_proper_of_no_rainbow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ)
    (hproper : paProper G col) (hno : ¬ paRainbow G col) : G.CliqueFree 3 := by
  classical
  intro t ht
  have hcard : t.card = 3 := ht.card_eq
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  have hpair := ht.isClique
  have hab_adj : G.Adj a b := hpair (by simp) (by simp) hab
  have hac_adj : G.Adj a c := hpair (by simp) (by simp) hac
  have hbc_adj : G.Adj b c := hpair (by simp) (by simp) hbc
  have he_ab : s(a, b) ∈ G.edgeSet := hab_adj
  have he_ac : s(a, c) ∈ G.edgeSet := hac_adj
  have he_bc : s(b, c) ∈ G.edgeSet := hbc_adj
  have hne_color : ∀ {e1 e2 : Sym2 V}, e1 ∈ G.edgeSet → e2 ∈ G.edgeSet →
      e1 ≠ e2 → col e1 ≠ col e2 := by
    intro e1 e2 he1 he2 hne hcol
    have hmem1 : e1 ∈ paColorClass G col (col e1) := by
      rw [mem_paColorClass_iff]
      exact ⟨he1, rfl⟩
    have hmem2 : e2 ∈ paColorClass G col (col e1) := by
      rw [mem_paColorClass_iff]
      exact ⟨he2, hcol.symm⟩
    have hgt : 1 < (paColorClass G col (col e1)).card :=
      Finset.one_lt_card.2 ⟨e1, hmem1, e2, hmem2, hne⟩
    have hle := hproper (col e1)
    omega
  have hne_ab_bc : s(a, b) ≠ s(b, c) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  have hne_ab_ac : s(a, b) ≠ s(a, c) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hbc h2
    · exact hab h2.symm
  have hne_ac_bc : s(a, c) ≠ s(b, c) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  refine hno ⟨a, b, c, hab, hbc, hac, hab_adj, hbc_adj, hac_adj, ?_, ?_, ?_⟩
  · exact hne_color he_ab he_bc hne_ab_bc
  · exact hne_color he_bc he_ac hne_ac_bc.symm
  · exact hne_color he_ab he_ac hne_ab_ac

lemma paRainbow_mono {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) (col : Sym2 V → ℕ) :
    paRainbow G col → paRainbow H col := by
  rintro ⟨a, b, c, hab, hbc, hac, adj_ab, adj_bc, adj_ac, h1, h2, h3⟩
  exact ⟨a, b, c, hab, hbc, hac, h adj_ab, h adj_bc, h adj_ac, h1, h2, h3⟩

lemma paRainbow_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) (v : V)
    (h : paRainbow (G.induce ({v}ᶜ : Set V)) (paInduceCol ({v}ᶜ : Set V) col)) :
    paRainbow G col := by
  rcases h with ⟨a, b, c, hab, hbc, hac, adj_ab, adj_bc, adj_ac, h1, h2, h3⟩
  refine ⟨a.val, b.val, c.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h' => hab (Subtype.ext h')
  · exact fun h' => hbc (Subtype.ext h')
  · exact fun h' => hac (Subtype.ext h')
  · exact SimpleGraph.induce_adj.1 adj_ab
  · exact SimpleGraph.induce_adj.1 adj_bc
  · exact SimpleGraph.induce_adj.1 adj_ac
  · simpa [paInduceCol] using h1
  · simpa [paInduceCol] using h2
  · simpa [paInduceCol] using h3

lemma mem_edgeSet_deleteEdges_singleton {V : Type*} (G : SimpleGraph V) (e1 e2 : Sym2 V) :
    e2 ∈ (G.deleteEdges ({e1} : Finset (Sym2 V))).edgeSet ↔
      e2 ∈ G.edgeSet ∧ e2 ≠ e1 := by
  classical
  refine Sym2.ind ?_ e2
  intro a b
  simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet, Finset.mem_singleton,
    Finset.mem_coe]

lemma paColorCount_deleteEdges_singleton_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) (e1 e2 : Sym2 V)
    (he1 : e1 ∈ G.edgeSet) (he2 : e2 ∈ G.edgeSet) (hne : e1 ≠ e2)
    (hcol : col e1 = col e2) :
    paColorCount (G.deleteEdges ({e1} : Finset (Sym2 V))) col = paColorCount G col := by
  classical
  have hset : paColors (G.deleteEdges ({e1} : Finset (Sym2 V))) col = paColors G col := by
    ext c
    rw [mem_paColors_iff_edge, mem_paColors_iff_edge]
    constructor
    · rintro ⟨e, he, hc⟩
      exact ⟨e, ((mem_edgeSet_deleteEdges_singleton G e1 e).1 he).1, hc⟩
    · rintro ⟨e, he, hc⟩
      by_cases h : e = e1
      · refine ⟨e2, ?_, ?_⟩
        · rw [mem_edgeSet_deleteEdges_singleton]
          exact ⟨he2, hne.symm⟩
        · exact hcol ▸ (h ▸ hc)
      · refine ⟨e, ?_, hc⟩
        rw [mem_edgeSet_deleteEdges_singleton]
        exact ⟨he, h⟩
  rw [paColorCount, hset, paColorCount]

lemma paEdgeCount_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    paEdgeCount (G.deleteEdges ({e} : Finset (Sym2 V))) = paEdgeCount G - 1 := by
  classical
  rw [paEdgeCount_eq_card, paEdgeCount_eq_card, SimpleGraph.edgeFinset_deleteEdges]
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem he]

lemma paSatCount_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) :
    (∑ v : V, paSatCount G col v) ≤ 2 * paColorCount G col := by
  classical
  rw [paSatCount_sum_eq]
  calc
    ∑ s ∈ paColors G col, (paSatVerts G col s).card
        ≤ ∑ s ∈ paColors G col, 2 := by
          refine Finset.sum_le_sum ?_
          intro s hs
          exact paSatVerts_card_le_two G col s ((mem_paColors G col s).1 hs)
    _ = 2 * paColorCount G col := by
          rw [paColorCount]
          simp
          omega

lemma paProper_of_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ)
    (heq : (∑ v : V, paSatCount G col v) = 2 * paColorCount G col) :
    paProper G col := by
  classical
  rw [paSatCount_sum_eq] at heq
  have hle : ∀ s ∈ paColors G col, (paSatVerts G col s).card ≤ 2 := by
    intro s hs
    exact paSatVerts_card_le_two G col s ((mem_paColors G col s).1 hs)
  have hsum2 : (∑ s ∈ paColors G col, (2 : ℕ)) = 2 * paColorCount G col := by
    rw [paColorCount]
    simp
    omega
  have heq2 : ∑ s ∈ paColors G col, (paSatVerts G col s).card =
      ∑ s ∈ paColors G col, (2 : ℕ) := by rw [heq, hsum2]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).1 heq2
  intro s
  by_cases hs : s ∈ paColors G col
  · have hcard : (paSatVerts G col s).card = 2 := hall s hs
    by_contra hgt
    push_neg at hgt
    obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 hgt
    have hle1 : (paSatVerts G col s).card ≤ 1 :=
      paSatVerts_card_le_one G col s ⟨e1, he1, e2, he2, hne⟩
    omega
  · have hempty : paColorClass G col s = ∅ := by
      by_contra hne
      exact hs ((mem_paColors G col s).2 (Finset.nonempty_iff_ne_empty.2 hne))
    rw [hempty]
    simp

lemma paNotProper_of_no_rainbow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : Sym2 V → ℕ) (hn : 1 ≤ Fintype.card V)
    (hcond : paEdgeCount G + paColorCount G col ≥
      Fintype.card V * (Fintype.card V + 1) / 2)
    (hno : ¬ paRainbow G col) : ¬ paProper G col := by
  classical
  intro hproper
  have hcf := paCliqueFree_of_proper_of_no_rainbow G col hproper hno
  have hbound := paEdgeCount_le_of_cliqueFree_three G hcf
  have hcolle := paColorCount_le_edgeCount G col
  set n := Fintype.card V with hn_def
  have h2 : 2 * (paEdgeCount G + paColorCount G col) ≥ n * (n + 1) := by
    have hdvd : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
    have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' hdvd
    have := Nat.mul_le_mul_left 2 hcond
    rwa [hdiv] at this
  have h4 : n * (n + 1) ≤ 4 * paEdgeCount G := by
    omega
  have hgt : n ^ 2 / 4 < paEdgeCount G := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    have hlt : n ^ 2 < n * (n + 1) := by nlinarith [hn]
    have : n ^ 2 < 4 * paEdgeCount G := by omega
    simpa [mul_comm] using this
  exact (not_lt_of_ge hbound) hgt

theorem paThm1_aux : ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
    Fintype.card V = n → 1 ≤ n → ∀ (G : SimpleGraph V) (col : Sym2 V → ℕ),
      paEdgeCount G + paColorCount G col ≥ n * (n + 1) / 2 →
      paRainbow G col := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard hn G col hcond
    classical
    rcases Nat.lt_or_ge n 2 with hlt | hge2
    · have hn1 : n = 1 := by omega
      subst hn1
      have he0 : paEdgeCount G = 0 := by
        have hcf : G.CliqueFree 3 := by
          intro t ht
          have h1 : t.card = 3 := ht.card_eq
          have h2 : t.card ≤ Fintype.card V := Finset.card_le_univ t
          omega
        have h := paEdgeCount_le_of_cliqueFree_three G hcf
        rw [hcard] at h
        simp at h
        omega
      have hc0 : paColorCount G col = 0 := by
        have := paColorCount_le_edgeCount G col
        omega
      omega
    · have hn2 : 2 ≤ n := hge2
      have aux : ∀ e : ℕ, ∀ (G : SimpleGraph V) (col : Sym2 V → ℕ),
          paEdgeCount G = e →
          paEdgeCount G + paColorCount G col ≥ n * (n + 1) / 2 →
          paRainbow G col := by
        intro e
        induction e using Nat.strong_induction_on with
        | ind e ihe =>
          intro G col he hcond
          by_contra hno
          have hcondCard : paEdgeCount G + paColorCount G col ≥
              Fintype.card V * (Fintype.card V + 1) / 2 := by
            rw [hcard]
            exact hcond
          have hnCard : 1 ≤ Fintype.card V := by rw [hcard]; exact hn
          have hnotproper := paNotProper_of_no_rainbow G col hnCard hcondCard hno
          have hex : ∃ s, ∃ e1 ∈ paColorClass G col s,
              ∃ e2 ∈ paColorClass G col s, e1 ≠ e2 := by
            by_contra h
            apply hnotproper
            intro s
            by_contra hgt
            push_neg at hgt
            obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 hgt
            exact h ⟨s, e1, he1, e2, he2, hne⟩
          have hEq : paEdgeCount G + paColorCount G col = n * (n + 1) / 2 := by
            by_contra hne
            have hgt : paEdgeCount G + paColorCount G col ≥ n * (n + 1) / 2 + 1 := by
              omega
            obtain ⟨s0, e1, he1, e2, he2, hne12⟩ := hex
            have he1_info := (mem_paColorClass_iff G col s0 e1).1 he1
            have he2_info := (mem_paColorClass_iff G col s0 e2).1 he2
            have hcol12 : col e1 = col e2 := by rw [he1_info.2, he2_info.2]
            have he1E : e1 ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).2 he1_info.1
            let G1 := G.deleteEdges ({e1} : Finset (Sym2 V))
            have hE1 : paEdgeCount G1 = paEdgeCount G - 1 :=
              paEdgeCount_deleteEdges_singleton G e1 he1E
            have hC1 : paColorCount G1 col = paColorCount G col :=
              paColorCount_deleteEdges_singleton_eq G col e1 e2 he1_info.1 he2_info.1
                hne12 hcol12
            have hepos : 1 ≤ paEdgeCount G := by
              rw [paEdgeCount_eq_card]
              exact Finset.card_pos.2 ⟨e1, he1E⟩
            have hcond1 : paEdgeCount G1 + paColorCount G1 col ≥ n * (n + 1) / 2 := by
              rw [hE1, hC1]
              omega
            have he1' : paEdgeCount G1 = e - 1 := by rw [hE1, he]
            have hrain1 := ihe (e - 1) (by omega) G1 col he1' hcond1
            exact hno (paRainbow_mono (SimpleGraph.deleteEdges_le _) col hrain1)
          have hdeg : ∀ v : V, paDegree G v + paSatCount G col v ≥ n + 1 := by
            intro v
            by_contra hv
            push_neg at hv
            let V' := ↥({v}ᶜ : Set V)
            let H : SimpleGraph V' := G.induce ({v}ᶜ : Set V)
            let col' : Sym2 V' → ℕ := paInduceCol ({v}ᶜ : Set V) col
            have hcard' : Fintype.card V' = n - 1 := by
              dsimp [V']
              rw [Fintype.card_compl_set]
              simp [hcard]
            have hE' : paEdgeCount H = paEdgeCount G - paDegree G v :=
              paEdgeCount_induce_compl G v
            have hC' : paColorCount H col' = paColorCount G col - paSatCount G col v :=
              paColorCount_induce_compl G col v
            have hdE : paDegree G v ≤ paEdgeCount G := paDegree_le_edgeCount G v
            have hsC' : paSatCount G col v ≤ paColorCount G col :=
              paSatCount_le_colorCount G col v
            have hcondH : paEdgeCount H + paColorCount H col' ≥
                (n - 1) * ((n - 1) + 1) / 2 := by
              rw [hE', hC']
              have hTsub : n * (n + 1) / 2 - n = (n - 1) * ((n - 1) + 1) / 2 := by
                cases n with
                | zero => omega
                | succ m =>
                  simp only [Nat.succ_sub_one]
                  have h2A : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
                    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
                  have hdiv : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
                    have h2 : (m + 1) * (m + 2) = 2 * (m * (m + 1) / 2 + (m + 1)) := by
                      have hL : (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := by ring
                      have hR : 2 * (m * (m + 1) / 2 + (m + 1))
                          = 2 * (m * (m + 1) / 2) + 2 * (m + 1) := by ring
                      rw [hL, hR, h2A]
                      ring
                    rw [h2, Nat.mul_div_right _ (by decide : 0 < 2)]
                  rw [hdiv]
                  omega
              omega
            have hrainH := ih (n - 1) (by omega) (V := V') hcard' (by omega) H col' hcondH
            exact hno (paRainbow_induce_compl G col v hrainH)
          have hsum_split : ∑ v : V, (paDegree G v + paSatCount G col v)
              = ∑ v : V, paDegree G v + ∑ v : V, paSatCount G col v := Finset.sum_add_distrib
          have hsum_ge : n * (n + 1) ≤ ∑ v : V, (paDegree G v + paSatCount G col v) := by
            calc
              n * (n + 1) = ∑ v : V, (n + 1) := by
                rw [Finset.sum_const, Finset.card_univ, hcard]
                simp
              _ ≤ ∑ v : V, (paDegree G v + paSatCount G col v) := by
                exact Finset.sum_le_sum (fun v _ => hdeg v)
          have hsum_le : ∑ v : V, (paDegree G v + paSatCount G col v) ≤ n * (n + 1) := by
            calc
              ∑ v : V, (paDegree G v + paSatCount G col v)
                  = ∑ v : V, paDegree G v + ∑ v : V, paSatCount G col v :=
                    Finset.sum_add_distrib
              _ = 2 * paEdgeCount G + ∑ v : V, paSatCount G col v := by
                    rw [paDegree_sum_eq]
              _ ≤ 2 * paEdgeCount G + 2 * paColorCount G col := by
                    exact Nat.add_le_add_left (paSatCount_sum_le G col) _
              _ = 2 * (paEdgeCount G + paColorCount G col) := by ring
              _ = 2 * (n * (n + 1) / 2) := by rw [hEq]
              _ = n * (n + 1) := by
                    have hdvd : 2 ∣ n * (n + 1) :=
                      even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
                    exact Nat.mul_div_cancel' hdvd
          have hsum_eq : ∑ v : V, (paDegree G v + paSatCount G col v) = n * (n + 1) :=
            le_antisymm hsum_le hsum_ge
          have hsum_s_eq : (∑ v : V, paSatCount G col v) = 2 * paColorCount G col := by
            have h := hsum_eq
            rw [hsum_split, paDegree_sum_eq] at h
            have h2T : n * (n + 1) = 2 * (n * (n + 1) / 2) := by
              have hdvd : 2 ∣ n * (n + 1) :=
                even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
              exact (Nat.mul_div_cancel' hdvd).symm
            rw [h2T] at h
            omega
          exact hnotproper (paProper_of_sum_eq G col hsum_s_eq)
      exact aux (paEdgeCount G) G col rfl hcond

/-- Theorem 1 of the paper. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → ℕ),
    1 ≤ n → paEdgeCount G + paColorCount G col ≥ n * (n + 1) / 2 →
      paRainbow G col

theorem prove_claim_1 : claim_1 := by
  intro n G col hn hcond
  exact paThm1_aux n (by simp) hn G col hcond

end Audit.A7282
