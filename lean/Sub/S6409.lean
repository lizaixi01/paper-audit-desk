import Audit.A4253
import Audit.A4253s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6409

open scoped Classical

private noncomputable def graphToEdges {v : ℕ} (G : SimpleGraph (Fin v)) : Finset (Finset (Fin v)) :=
  ((Finset.univ : Finset (Fin v)).powersetCard 2).filter
    (fun e => ∃ x y : Fin v, x ≠ y ∧ e = {x, y} ∧ G.Adj x y)

private def edgesToGraph {v : ℕ} (E : Finset (Finset (Fin v))) : SimpleGraph (Fin v) where
  Adj x y := x ≠ y ∧ ({x, y} : Finset (Fin v)) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma graphToEdges_subset {v : ℕ} (G : SimpleGraph (Fin v)) :
    graphToEdges G ⊆ (Finset.univ : Finset (Fin v)).powersetCard 2 :=
  Finset.filter_subset _ _

private lemma mem_graphToEdges_pair {v : ℕ} (G : SimpleGraph (Fin v)) (x y : Fin v) :
    ({x, y} : Finset (Fin v)) ∈ graphToEdges G ↔ G.Adj x y := by
  simp only [graphToEdges, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨_, a, b, _, hab, hadj⟩
    have ha : a ∈ ({x, y} : Finset (Fin v)) := hab ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({x, y} : Finset (Fin v)) := hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (G.loopless.irrefl _ hadj).elim
      · rw [Finset.mem_singleton.mp hb'] at hadj; exact hadj
    · rw [Finset.mem_singleton.mp ha'] at hadj
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hadj.symm
      · rw [Finset.mem_singleton.mp hb'] at hadj; exact (G.loopless.irrefl _ hadj).elim
  · intro hadj
    have hne : x ≠ y := G.ne_of_adj hadj
    exact ⟨Finset.card_pair hne, x, y, hne, rfl, hadj⟩

private lemma edgesToGraph_graphToEdges {v : ℕ} (G : SimpleGraph (Fin v)) :
    edgesToGraph (graphToEdges G) = G := by
  ext x y
  simp only [edgesToGraph, mem_graphToEdges_pair]
  exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩

private lemma graphToEdges_edgesToGraph {v : ℕ} {E : Finset (Finset (Fin v))}
    (hE : E ⊆ (Finset.univ : Finset (Fin v)).powersetCard 2) :
    graphToEdges (edgesToGraph E) = E := by
  ext e
  constructor
  · intro he
    simp only [graphToEdges, Finset.mem_filter] at he
    obtain ⟨_, x, y, _, rfl, _, hxy⟩ := he
    exact hxy
  · intro he
    have hcard : e.card = 2 := (Finset.mem_powersetCard.mp (hE he)).2
    obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    exact (mem_graphToEdges_pair (edgesToGraph E) x y).mpr ⟨hne, he⟩

private lemma edgeFinset_card_eq_graphToEdges_card {v : ℕ} (G : SimpleGraph (Fin v)) :
    G.edgeFinset.card = (graphToEdges G).card := by
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he
    rcases e with ⟨x, y⟩
    have hadj : G.Adj x y := G.mem_edgeFinset.mp he
    simpa [Sym2.toFinset_mk_eq] using (mem_graphToEdges_pair G x y).mpr hadj
  · intro e₁ he₁ e₂ he₂ hEq
    rcases e₁ with ⟨x₁, y₁⟩
    rcases e₂ with ⟨x₂, y₂⟩
    have h1 : G.Adj x₁ y₁ := G.mem_edgeFinset.mp he₁
    have hset : ({x₁, y₁} : Finset (Fin v)) = {x₂, y₂} := by
      simpa [Sym2.toFinset_mk_eq] using hEq
    have hx1 : x₁ ∈ ({x₂, y₂} : Finset (Fin v)) := hset ▸ Finset.mem_insert_self x₁ {y₁}
    have hy1 : y₁ ∈ ({x₂, y₂} : Finset (Fin v)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    rcases Finset.mem_insert.mp hx1 with rfl | hx1'
    · rcases Finset.mem_insert.mp hy1 with rfl | hy1'
      · exact (G.loopless.irrefl _ h1).elim
      · rw [Finset.mem_singleton.mp hy1']
    · rw [Finset.mem_singleton.mp hx1'] at h1 ⊢
      rcases Finset.mem_insert.mp hy1 with rfl | hy1'
      · exact Sym2.eq_swap
      · rw [Finset.mem_singleton.mp hy1'] at h1; exact (G.loopless.irrefl _ h1).elim
  · intro e he
    simp only [graphToEdges, Finset.mem_filter] at he
    obtain ⟨_, x, y, _, rfl, hadj⟩ := he
    exact ⟨s(x, y), G.mem_edgeFinset.mpr hadj, by simp [Sym2.toFinset_mk_eq]⟩

private lemma inducedEdgeCount_eq {v : ℕ} (H : SimpleGraph (Fin v)) (S : Finset (Fin v))
    (dec : DecidablePred (fun e : Finset (Fin v) => e ⊆ S)) :
    Audit.A4253s14.inducedEdgeCount H S =
      (@Finset.filter _ _ dec (graphToEdges H)).card := by
  unfold Audit.A4253s14.inducedEdgeCount
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he
    rcases e with ⟨x, y⟩
    obtain ⟨heH, hsub⟩ := Finset.mem_filter.mp he
    have hadj : H.Adj x y := H.mem_edgeFinset.mp heH
    rw [Finset.mem_filter]
    refine ⟨by simpa [Sym2.toFinset_mk_eq] using (mem_graphToEdges_pair H x y).mpr hadj, ?_⟩
    intro z hz
    exact hsub z (Sym2.mem_toFinset.mp hz)
  · intro e₁ he₁ e₂ he₂ hEq
    rcases e₁ with ⟨x₁, y₁⟩
    rcases e₂ with ⟨x₂, y₂⟩
    have h1 : H.Adj x₁ y₁ := H.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
    have hset : ({x₁, y₁} : Finset (Fin v)) = {x₂, y₂} := by
      simpa [Sym2.toFinset_mk_eq] using hEq
    have hx1 : x₁ ∈ ({x₂, y₂} : Finset (Fin v)) := hset ▸ Finset.mem_insert_self x₁ {y₁}
    have hy1 : y₁ ∈ ({x₂, y₂} : Finset (Fin v)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    rcases Finset.mem_insert.mp hx1 with rfl | hx1'
    · rcases Finset.mem_insert.mp hy1 with rfl | hy1'
      · exact (H.loopless.irrefl _ h1).elim
      · rw [Finset.mem_singleton.mp hy1']
    · rw [Finset.mem_singleton.mp hx1'] at h1 ⊢
      rcases Finset.mem_insert.mp hy1 with rfl | hy1'
      · exact Sym2.eq_swap
      · rw [Finset.mem_singleton.mp hy1'] at h1; exact (H.loopless.irrefl _ h1).elim
  · intro e he
    obtain ⟨heH, hsub⟩ := Finset.mem_filter.mp he
    simp only [graphToEdges, Finset.mem_filter] at heH
    obtain ⟨_, x, y, _, rfl, hadj⟩ := heH
    refine ⟨s(x, y), Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hadj, ?_⟩, by simp [Sym2.toFinset_mk_eq]⟩
    intro z hz
    exact hsub (by simpa [Sym2.toFinset_mk_eq] using Sym2.mem_toFinset.mpr hz)

private lemma density_eq_m2_gen {v : ℕ} (H : SimpleGraph (Fin v)) (E : Finset (Finset (Fin v)))
    (hHE : graphToEdges H = E) (hv : 3 ≤ v)
    (dec1 : DecidablePred (fun V : Finset (Fin v) => 2 < V.card))
    (dec2 : ∀ V : Finset (Fin v), DecidablePred (fun e : Finset (Fin v) => e ⊆ V)) :
    sSup ((fun x : Finset (Fin v) × Finset (Finset (Fin v)) =>
        ((x.2.card : ℝ) - 1) / ((x.1.card : ℝ) - ((2 : ℕ) : ℝ))) ''
      ((((@Finset.filter _ _ dec1 ((Finset.univ : Finset (Fin v)).powerset)).biUnion
        (fun V => ((@Finset.filter _ _ (dec2 V) E).powerset).image (fun S => (V, S)))) :
        Finset _) : Set _)) =
      Audit.A4253s14.m2 H := by
  subst hHE
  unfold Audit.A4253s14.m2
  set A : Set ℝ :=
    (((Finset.univ.filter (fun S : Finset (Fin v) => 3 ≤ S.card)).image
      (fun S => ((Audit.A4253s14.inducedEdgeCount H S : ℝ) - 1) / ((S.card : ℝ) - 2))) : Set ℝ)
  set B : Set ℝ :=
    (fun x : Finset (Fin v) × Finset (Finset (Fin v)) =>
        ((x.2.card : ℝ) - 1) / ((x.1.card : ℝ) - ((2 : ℕ) : ℝ))) ''
      ((((@Finset.filter _ _ dec1 ((Finset.univ : Finset (Fin v)).powerset)).biUnion
        (fun V => ((@Finset.filter _ _ (dec2 V) (graphToEdges H)).powerset).image (fun S => (V, S)))) :
        Finset _) : Set _)
  have hAne : A.Nonempty := by
    refine ⟨((Audit.A4253s14.inducedEdgeCount H Finset.univ : ℝ) - 1) /
      (((Finset.univ : Finset (Fin v)).card : ℝ) - 2), ?_⟩
    simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.univ, by simpa using hv, rfl⟩
  have hAsubB : A ⊆ B := by
    intro y hy
    simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨V, hV, rfl⟩ := hy
    refine ⟨(V, @Finset.filter _ _ (dec2 V) (graphToEdges H)), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and, Finset.mem_image]
      exact ⟨V, by omega, @Finset.filter _ _ (dec2 V) (graphToEdges H), Finset.Subset.rfl, rfl⟩
    · dsimp only
      rw [inducedEdgeCount_eq H V (dec2 V)]
      norm_num
  have hBne : B.Nonempty := hAne.mono hAsubB
  have hAbf : BddAbove A := Finset.bddAbove _
  have hBbf : BddAbove B := (Set.Finite.image _ (Finset.finite_toSet _)).bddAbove
  apply le_antisymm
  · refine csSup_le hBne ?_
    rintro y ⟨⟨V, S⟩, hVS, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, Finset.mem_image] at hVS
    obtain ⟨V', hV', S', hS', hEq⟩ := hVS
    cases hEq
    have hV3 : 3 ≤ V.card := by omega
    have hV2pos : (0 : ℝ) < (V.card : ℝ) - 2 := by
      have : (2 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV'
      linarith
    have hScard : (S.card : ℝ) ≤ (Audit.A4253s14.inducedEdgeCount H V : ℝ) := by
      rw [inducedEdgeCount_eq H V (dec2 V)]
      exact_mod_cast Finset.card_le_card hS'
    have hle : ((S.card : ℝ) - 1) / ((V.card : ℝ) - ((2 : ℕ) : ℝ)) ≤
        ((Audit.A4253s14.inducedEdgeCount H V : ℝ) - 1) / ((V.card : ℝ) - 2) := by
      norm_num
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hV2pos)
    have hmemA : ((Audit.A4253s14.inducedEdgeCount H V : ℝ) - 1) / ((V.card : ℝ) - 2) ∈ A := by
      simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨V, hV3, rfl⟩
    exact hle.trans (le_csSup hAbf hmemA)
  · exact csSup_le_csSup hBbf hAne hAsubB

private def cycleWalkAux {v len : ℕ} (H : SimpleGraph (Fin v)) (hlen : 3 ≤ len)
    (f : Fin len ↪ Fin v)
    (hadj : ∀ i : Fin len, H.Adj (f i) (f ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩)) :
    ∀ m : ℕ, m ≤ len → H.Walk (f ⟨(len - m) % len, Nat.mod_lt _ (by omega)⟩) (f ⟨0, by omega⟩)
  | 0, _ =>
      SimpleGraph.Walk.nil.copy (congrArg f (Fin.ext (by simp))) rfl
  | m + 1, hm =>
      have hidx : (len - (m + 1)) % len = len - (m + 1) := Nat.mod_eq_of_lt (by omega)
      have hnext : ((len - (m + 1)) % len + 1) % len = (len - m) % len := by
        rw [hidx]
        have : len - (m + 1) + 1 = len - m := by omega
        rw [this]
      SimpleGraph.Walk.cons
        (by
          have ha := hadj ⟨(len - (m + 1)) % len, Nat.mod_lt _ (by omega)⟩
          exact (show (⟨((len - (m + 1)) % len + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) =
              ⟨(len - m) % len, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext) ▸ ha)
        (cycleWalkAux H hlen f hadj m (by omega))

private lemma cycleWalkAux_support {v len : ℕ} (H : SimpleGraph (Fin v)) (hlen : 3 ≤ len)
    (f : Fin len ↪ Fin v)
    (hadj : ∀ i : Fin len, H.Adj (f i) (f ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩)) :
    ∀ (m : ℕ) (hm : m ≤ len),
      (cycleWalkAux H hlen f hadj m hm).support =
        (List.range m).map (fun j => f ⟨(len - m + j) % len, Nat.mod_lt _ (by omega)⟩) ++
          [f ⟨0, by omega⟩]
  | 0, _ => by
      simp only [cycleWalkAux, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
        List.range_zero, List.map_nil, List.nil_append]
  | m + 1, hm => by
      simp only [cycleWalkAux, SimpleGraph.Walk.support_cons,
        cycleWalkAux_support H hlen f hadj m (by omega), List.range_succ_eq_map,
        List.map_cons, List.map_map, List.cons_append]
      congr 1
      · congr 1
        refine List.map_congr_left fun j hj => ?_
        have hjlt : j < m := List.mem_range.mp hj
        congr 1
        apply Fin.ext
        dsimp only [Function.comp_apply]
        have : len - m + j = len - (m + 1) + (j + 1) := by omega
        rw [this]

private lemma cycle_iff_not_acyclic {v : ℕ} (H : SimpleGraph (Fin v)) :
    (∃ len : ℕ, 3 ≤ len ∧ ∃ f : Fin len ↪ Fin v, ∀ i : Fin len,
      ∃ hpos : 0 < len, ({f i, f ⟨(i.val + 1) % len, Nat.mod_lt _ hpos⟩} : Finset (Fin v)) ∈
        graphToEdges H) ↔
      ¬ H.IsAcyclic := by
  constructor
  · rintro ⟨len, hlen, f, hEdge⟩ hacyc
    have hadj : ∀ i : Fin len, H.Adj (f i) (f ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      obtain ⟨_, he⟩ := hEdge i
      exact (mem_graphToEdges_pair H _ _).mp he
    let w : H.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩) :=
      (cycleWalkAux H hlen f hadj len le_rfl).copy (congrArg f (Fin.ext (by simp))) rfl
    have hsupp : w.support =
        (List.range len).map (fun j => f ⟨j % len, Nat.mod_lt _ (by omega)⟩) ++
          [f ⟨0, by omega⟩] := by
      simp only [w, SimpleGraph.Walk.support_copy]
      simpa using cycleWalkAux_support H hlen f hadj len le_rfl
    have htail : w.support.tail =
        (List.range (len - 1)).map (fun j => f ⟨(j + 1) % len, Nat.mod_lt _ (by omega)⟩) ++
          [f ⟨0, by omega⟩] := by
      have hlen1 : len = (len - 1) + 1 := by omega
      have hrange : List.range len = 0 :: (List.range (len - 1)).map Nat.succ := by
        conv_lhs => rw [hlen1, List.range_succ_eq_map]
      rw [hsupp, hrange]
      simp only [List.map_cons, List.map_map, List.cons_append, List.tail_cons]
      rfl
    have hnodup : w.support.tail.Nodup := by
      rw [htail, List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · refine List.Nodup.map_on ?_ List.nodup_range
        intro a ha b hb hEq
        have ha' : a < len - 1 := List.mem_range.mp ha
        have hb' : b < len - 1 := List.mem_range.mp hb
        have hfin := congrArg Fin.val (f.injective hEq)
        simp only [Nat.mod_eq_of_lt (show a + 1 < len by omega),
          Nat.mod_eq_of_lt (show b + 1 < len by omega)] at hfin
        omega
      · intro x hx y hy
        rw [List.mem_singleton.mp hy]
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj' : j < len - 1 := List.mem_range.mp hj
        intro hEq
        have hfin := congrArg Fin.val (f.injective hEq)
        simp only [Nat.mod_eq_of_lt (show j + 1 < len by omega)] at hfin
        omega
    have hwlen : w.length = len := by
      have h := w.length_support
      rw [hsupp, List.length_append, List.length_map, List.length_range, List.length_singleton] at h
      omega
    have hne : w ≠ SimpleGraph.Walk.nil := by
      intro hnil
      rw [hnil] at hwlen
      simp at hwlen
      omega
    have htrail : w.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def]
      have hedge_len : w.edges.length = len := by rw [SimpleGraph.Walk.length_edges, hwlen]
      rw [List.nodup_iff_injective_getElem]
      intro a b hEq
      have ha : a.val < w.edges.length := a.isLt
      have hb : b.val < w.edges.length := b.isLt
      have ha' : a.val < len := by omega
      have hb' : b.val < len := by omega
      have hget : ∀ k (hk : k < w.edges.length),
          w.edges[k] = s(f ⟨k % len, Nat.mod_lt _ (by omega)⟩,
            f ⟨(k + 1) % len, Nat.mod_lt _ (by omega)⟩) := by
        intro k hk
        have hklt : k < w.length := by rwa [SimpleGraph.Walk.length_edges] at hk
        rw [SimpleGraph.Walk.getElem_edges hk]
        have hsupp_k : ∀ i (hi : i ≤ len),
            w.getVert i = f ⟨i % len, Nat.mod_lt _ (by omega)⟩ := by
          intro i hi
          rw [SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
          simp only [hsupp]
          by_cases hilt : i < len
          · rw [List.getElem_append_left (by simp [hilt]), List.getElem_map, List.getElem_range]
          · have hiEq : i = len := by omega
            subst hiEq
            rw [List.getElem_append_right (by simp)]
            simp
        rw [hsupp_k k (by omega), hsupp_k (k + 1) (by omega)]
      have hEq' : w.edges[a.val]'ha = w.edges[b.val]'hb := hEq
      rw [hget a.val ha, hget b.val hb, Sym2.eq_iff] at hEq'
      rcases hEq' with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hfin := congrArg Fin.val (f.injective h1)
        simp only [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hfin
        exact Fin.ext hfin
      · have hfin1 := congrArg Fin.val (f.injective h1)
        have hfin2 := congrArg Fin.val (f.injective h2)
        simp only [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hfin1 hfin2
        apply Fin.ext
        by_cases ha1 : a.val + 1 < len <;> by_cases hb1 : b.val + 1 < len
        · simp only [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hfin1 hfin2; omega
        · have hbEq : b.val + 1 = len := by omega
          simp only [hbEq, Nat.mod_self, Nat.mod_eq_of_lt ha1] at hfin1 hfin2; omega
        · have haEq : a.val + 1 = len := by omega
          simp only [haEq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hfin1 hfin2; omega
        · omega
    exact hacyc w ⟨⟨htrail, hne⟩, hnodup⟩
  · intro hnot
    unfold SimpleGraph.IsAcyclic at hnot
    push Not at hnot
    obtain ⟨u, c, hc⟩ := hnot
    let len := c.length
    have hlen : 3 ≤ len := hc.three_le_length
    have hinj : Function.Injective (fun i : Fin len => c.getVert i.val) := by
      intro i j hEq
      dsimp only at hEq
      have hnodup := hc.support_nodup
      have htail_len : c.support.tail.length = len := by
        have h := c.length_support
        rw [List.length_tail, h]
        omega
      have htail_get : ∀ k (hk : k < len),
          c.support.tail[k]'(by omega) = c.getVert (k + 1) := by
        intro k hk
        rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
      have hinj_tail := List.nodup_iff_injective_getElem.mp hnodup
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · exact Fin.ext (by omega)
        · have h0 : c.getVert 0 = c.getVert len := by
            rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
          have h1 : c.support.tail[(⟨len - 1, by omega⟩ : Fin c.support.tail.length).val] =
              c.support.tail[(⟨j.val - 1, by omega⟩ : Fin c.support.tail.length).val] := by
            dsimp only
            rw [htail_get (len - 1) (by omega), htail_get (j.val - 1) (by omega)]
            have ha1 : len - 1 + 1 = len := by omega
            have hb1 : j.val - 1 + 1 = j.val := by omega
            rw [ha1, hb1, ← h0, ← hi0, hEq]
          have hidx := hinj_tail h1
          have hval := congrArg Fin.val hidx
          dsimp only at hval
          omega
      · by_cases hj0 : j.val = 0
        · have h0 : c.getVert 0 = c.getVert len := by
            rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
          have h1 : c.support.tail[(⟨i.val - 1, by omega⟩ : Fin c.support.tail.length).val] =
              c.support.tail[(⟨len - 1, by omega⟩ : Fin c.support.tail.length).val] := by
            dsimp only
            rw [htail_get (i.val - 1) (by omega), htail_get (len - 1) (by omega)]
            have ha1 : i.val - 1 + 1 = i.val := by omega
            have hb1 : len - 1 + 1 = len := by omega
            rw [ha1, hb1, ← h0, ← hj0, hEq]
          have hidx := hinj_tail h1
          have hval := congrArg Fin.val hidx
          dsimp only at hval
          omega
        · have h1 : c.support.tail[(⟨i.val - 1, by omega⟩ : Fin c.support.tail.length).val] =
              c.support.tail[(⟨j.val - 1, by omega⟩ : Fin c.support.tail.length).val] := by
            dsimp only
            rw [htail_get (i.val - 1) (by omega), htail_get (j.val - 1) (by omega)]
            have ha1 : i.val - 1 + 1 = i.val := by omega
            have hb1 : j.val - 1 + 1 = j.val := by omega
            rw [ha1, hb1, hEq]
          have hidx := hinj_tail h1
          have hval := congrArg Fin.val hidx
          dsimp only at hval
          exact Fin.ext (by omega)
    refine ⟨len, hlen, ⟨fun i => c.getVert i.val, hinj⟩, fun i => ⟨by omega, ?_⟩⟩
    rw [mem_graphToEdges_pair]
    have hadj := c.adj_getVert_succ i.isLt
    by_cases hilt : i.val + 1 < len
    · simpa [Nat.mod_eq_of_lt hilt] using hadj
    · have hEq : i.val + 1 = len := by omega
      have h0 : c.getVert len = c.getVert 0 := by
        rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      simpa [hEq, Nat.mod_self, h0] using hadj

private lemma three_le_v_of_not_acyclic {v : ℕ} (H : SimpleGraph (Fin v))
    (hnot : ¬ H.IsAcyclic) : 3 ≤ v := by
  obtain ⟨len, hlen, f, _⟩ := (cycle_iff_not_acyclic H).mpr hnot
  have hle : len ≤ v := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  omega

private lemma ramsey_iff_gen {v n r : ℕ} (hr : 1 ≤ r)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin v)) (EH : Finset (Finset (Fin v)))
    (hHE : graphToEdges H = EH) :
    Audit.A4253s14.RamseyArrow G H r ↔
      ∀ color : {e // e ∈ graphToEdges G} → Fin r,
        ∃ i : Fin r, ∃ f : Fin v ↪ Fin n,
          ∃ hsub : EH.map ⟨Finset.map f, Finset.map_injective f⟩ ⊆ graphToEdges G,
            ∀ e : {e // e ∈ EH.map ⟨Finset.map f, Finset.map_injective f⟩},
              color ⟨e.val, hsub e.property⟩ = i := by
  subst hHE
  constructor
  · intro h color
    let col : Sym2 (Fin n) → Fin r := fun s =>
      if hs : s.toFinset ∈ graphToEdges G then color ⟨s.toFinset, hs⟩ else ⟨0, by omega⟩
    obtain ⟨c, f, hf⟩ := h col
    have hsub : (graphToEdges H).map ⟨Finset.map f, Finset.map_injective f⟩ ⊆ graphToEdges G := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      simp only [graphToEdges, Finset.mem_filter] at he'
      obtain ⟨_, x, y, _, rfl, hadj⟩ := he'
      have hmap : Finset.map f {x, y} = {f x, f y} := by ext z; simp
      simpa [hmap] using (mem_graphToEdges_pair G (f x) (f y)).mpr (hf x y hadj).1
    refine ⟨c, f, hsub, fun ⟨e, he⟩ => ?_⟩
    obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp he
    simp only [graphToEdges, Finset.mem_filter] at he'
    obtain ⟨_, x, y, _, rfl, hadj⟩ := he'
    have hmap : Finset.map f {x, y} = {f x, f y} := by ext z; simp
    have hEq' : ({f x, f y} : Finset (Fin n)) = e := by simpa [hmap] using hEq
    have hmem : ({f x, f y} : Finset (Fin n)) ∈ graphToEdges G := hEq' ▸ hsub he
    have hcol : col s(f x, f y) = c := (hf x y hadj).2
    dsimp only [col] at hcol
    have htoFin : s(f x, f y).toFinset = {f x, f y} := by simp [Sym2.toFinset_mk_eq]
    have hs : s(f x, f y).toFinset ∈ graphToEdges G := by rwa [htoFin]
    rw [dite_eq_left hs] at hcol
    convert hcol using 2
    exact Subtype.ext (hEq'.symm.trans htoFin.symm)
  · intro h col
    let color : {e // e ∈ graphToEdges G} → Fin r := fun ⟨e, he⟩ =>
      let hpair : ∃ x y : Fin n, x ≠ y ∧ e = {x, y} ∧ G.Adj x y := (Finset.mem_filter.mp he).2
      let x := Classical.choose hpair
      let y := Classical.choose (Classical.choose_spec hpair)
      col s(x, y)
    have hcolor_pair : ∀ (x y : Fin n) (hadj : G.Adj x y),
        color ⟨{x, y}, (mem_graphToEdges_pair G x y).mpr hadj⟩ = col s(x, y) := by
      intro x y hadj
      dsimp only [color]
      let hpair : ∃ a b : Fin n, a ≠ b ∧ ({x, y} : Finset (Fin n)) = {a, b} ∧ G.Adj a b :=
        (Finset.mem_filter.mp ((mem_graphToEdges_pair G x y).mpr hadj)).2
      let a := Classical.choose hpair
      let b := Classical.choose (Classical.choose_spec hpair)
      have hab : a ≠ b ∧ ({x, y} : Finset (Fin n)) = {a, b} ∧ G.Adj a b :=
        Classical.choose_spec (Classical.choose_spec hpair)
      have hs : s(a, b) = s(x, y) := by
        have ha : a ∈ ({x, y} : Finset (Fin n)) := hab.2.1 ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ ({x, y} : Finset (Fin n)) := hab.2.1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        rcases Finset.mem_insert.mp ha with haEq | ha'
        · rcases Finset.mem_insert.mp hb with hbEq | hb'
          · exact (hab.1 (haEq.trans hbEq.symm)).elim
          · rw [haEq, Finset.mem_singleton.mp hb']
        · have haEq := Finset.mem_singleton.mp ha'
          rcases Finset.mem_insert.mp hb with hbEq | hb'
          · rw [haEq, hbEq]; exact Sym2.eq_swap
          · exact (hab.1 (haEq.trans (Finset.mem_singleton.mp hb').symm)).elim
      exact congrArg col hs
    obtain ⟨c, f, hsub, hmono⟩ := h color
    refine ⟨c, f, fun x y hadj => ?_⟩
    have heH : ({x, y} : Finset (Fin v)) ∈ graphToEdges H := (mem_graphToEdges_pair H x y).mpr hadj
    have hmap : Finset.map f {x, y} = {f x, f y} := by ext z; simp
    have heCopy : ({f x, f y} : Finset (Fin n)) ∈
        (graphToEdges H).map ⟨Finset.map f, Finset.map_injective f⟩ :=
      Finset.mem_map.mpr ⟨{x, y}, heH, by simp⟩
    have hGadj : G.Adj (f x) (f y) := (mem_graphToEdges_pair G (f x) (f y)).mp (hsub heCopy)
    refine ⟨hGadj, ?_⟩
    rw [← hcolor_pair (f x) (f y) hGadj]
    exact hmono ⟨{f x, f y}, heCopy⟩

private lemma probGnp_eq {n : ℕ} (p : ℝ)
    (P : SimpleGraph (Fin n) → Prop)
    (Q : Finset (Finset (Fin n)) → Prop)
    (hPQ : ∀ G : SimpleGraph (Fin n), P G ↔ Q (graphToEdges G))
    (dec : DecidablePred Q) :
    Audit.A4253s14.probGnp n p P =
      ∑ E ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset,
        @ite ℝ (Q E) (dec E)
          (p ^ E.card * (1 - p) ^ (((Finset.univ : Finset (Fin n)).powersetCard 2).card - E.card))
          0 := by
  unfold Audit.A4253s14.probGnp
  refine Finset.sum_bij (fun G _ => graphToEdges G) ?_ ?_ ?_ ?_
  · intro G _
    exact Finset.mem_powerset.mpr (graphToEdges_subset G)
  · intro G₁ _ G₂ _ hEq
    rw [← edgesToGraph_graphToEdges G₁, ← edgesToGraph_graphToEdges G₂, hEq]
  · intro E hE
    exact ⟨edgesToGraph E, Finset.mem_univ _, graphToEdges_edgesToGraph (Finset.mem_powerset.mp hE)⟩
  · intro G _
    have hcard : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = Nat.choose n 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard, edgeFinset_card_eq_graphToEdges_card G]
    by_cases hP : P G
    · have hQ : Q (graphToEdges G) := (hPQ G).mp hP
      rw [ite_eq_left hP, ite_eq_left hQ]
    · have hQ : ¬ Q (graphToEdges G) := fun h => hP ((hPQ G).mpr h)
      rw [ite_eq_right hP, ite_eq_right hQ]

theorem solution : Audit.A4253.claim_14 ↔ Audit.A4253s14.claim_1 := by
  constructor
  · intro h v H hnot r hr
    have hv : 3 ≤ v := three_le_v_of_not_acyclic H hnot
    have hcyc := (cycle_iff_not_acyclic H).mpr hnot
    obtain ⟨c, C, hc, hC, hlim⟩ := h v (graphToEdges H) (graphToEdges_subset H) hcyc r (by omega)
    refine ⟨c, C, hc, hC, fun p hp => ?_⟩
    have hpr := hlim p hp
    constructor
    · intro hup
      have h1 := hpr.1 (by
        filter_upwards [hup] with n hn
        have hEq : (n : ℝ) ^ (-1 / Audit.A4253s14.m2 H) = (n : ℝ) ^ (-(1 / Audit.A4253s14.m2 H)) := by
          rw [neg_div]
        exact (congrArg (fun d => C * (n : ℝ) ^ (-1 / d) ≤ p n)
          (density_eq_m2_gen H (graphToEdges H) rfl hv _ _)).mpr (by rwa [hEq]))
      exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 1))
        (funext fun n => probGnp_eq (p n) _ _ (fun G => ramsey_iff_gen hr G H (graphToEdges H) rfl) _)).mpr h1
    · intro hlo
      have h0 := hpr.2 (by
        filter_upwards [hlo] with n hn
        have hEq : (n : ℝ) ^ (-1 / Audit.A4253s14.m2 H) = (n : ℝ) ^ (-(1 / Audit.A4253s14.m2 H)) := by
          rw [neg_div]
        exact (congrArg (fun d => p n ≤ c * (n : ℝ) ^ (-1 / d))
          (density_eq_m2_gen H (graphToEdges H) rfl hv _ _)).mpr (by rwa [hEq]))
      exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 0))
        (funext fun n => probGnp_eq (p n) _ _ (fun G => ramsey_iff_gen hr G H (graphToEdges H) rfl) _)).mpr h0
  · intro h v E hE hcyc r hr
    let H := edgesToGraph E
    have hHE : graphToEdges H = E := graphToEdges_edgesToGraph hE
    have hnot : ¬ H.IsAcyclic := (cycle_iff_not_acyclic H).mp (hHE.symm ▸ hcyc)
    have hv : 3 ≤ v := three_le_v_of_not_acyclic H hnot
    have hr1 : 1 ≤ r := Nat.succ_le_of_lt hr
    obtain ⟨c, C, hc, hC, hlim⟩ := h v H hnot r hr1
    refine ⟨c, C, hc, hC, fun p hp => ?_⟩
    have hpr := hlim p hp
    constructor
    · intro hup
      have h1 := hpr.1 (by
        filter_upwards [hup] with n hn
        have hEq : (n : ℝ) ^ (-1 / Audit.A4253s14.m2 H) = (n : ℝ) ^ (-(1 / Audit.A4253s14.m2 H)) := by
          rw [neg_div]
        rw [← hEq]
        exact (congrArg (fun d => C * (n : ℝ) ^ (-1 / d) ≤ p n)
          (density_eq_m2_gen H E hHE hv _ _)).mp hn)
      exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 1))
        (funext fun n => probGnp_eq (p n) _ _ (fun G => ramsey_iff_gen hr1 G H E hHE) _)).mp h1
    · intro hlo
      have h0 := hpr.2 (by
        filter_upwards [hlo] with n hn
        have hEq : (n : ℝ) ^ (-1 / Audit.A4253s14.m2 H) = (n : ℝ) ^ (-(1 / Audit.A4253s14.m2 H)) := by
          rw [neg_div]
        rw [← hEq]
        exact (congrArg (fun d => p n ≤ c * (n : ℝ) ^ (-1 / d))
          (density_eq_m2_gen H E hHE hv _ _)).mp hn)
      exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 0))
        (funext fun n => probGnp_eq (p n) _ _ (fun G => ramsey_iff_gen hr1 G H E hHE) _)).mp h0

end Sub.S6409
