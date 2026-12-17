import Audit.A4253
import Audit.A4253s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6425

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
    Audit.A4253s3.inducedEdgeCount H S =
      (@Finset.filter _ _ dec (graphToEdges H)).card := by
  unfold Audit.A4253s3.inducedEdgeCount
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

private lemma chi_eq_bmsChromatic {v : ℕ} (H : SimpleGraph (Fin v)) :
    Audit.A4253s3.chi H =
      sInf {k : ℕ | ∃ f : Fin v → Fin k, ∀ e ∈ graphToEdges H, Set.InjOn f (e : Set (Fin v))} := by
  unfold Audit.A4253s3.chi
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun e he => ?_⟩
    simp only [graphToEdges, Finset.mem_filter] at he
    obtain ⟨_, x, y, _, rfl, hadj⟩ := he
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (hcol _ _ hadj hab).elim
    · exact (hcol _ _ hadj.symm hab).elim
    · rfl
  · rintro ⟨f, hf⟩
    refine ⟨f, fun x y hadj hEq => ?_⟩
    have hinj := hf {x, y} ((mem_graphToEdges_pair H x y).mpr hadj)
    have hxy : x = y := hinj (Finset.mem_insert_self x {y})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hEq
    exact H.ne_of_adj hadj hxy

private lemma hasMaxDeg_iff_gen {v : ℕ} (H : SimpleGraph (Fin v)) (E : Finset (Finset (Fin v)))
    (hHE : graphToEdges H = E)
    (dec : ∀ u : Fin v, DecidablePred (fun e : Finset (Fin v) => u ∈ e)) :
    Audit.A4253s3.HasMaxDegAtLeastTwo H ↔
      ∃ u : Fin v, 2 ≤ (@Finset.filter _ _ (dec u) E).card := by
  subst hHE
  unfold Audit.A4253s3.HasMaxDegAtLeastTwo
  refine exists_congr fun u => ?_
  have hcard : (Finset.univ.filter (fun w : Fin v => H.Adj u w)).card =
      (@Finset.filter _ _ (dec u) (graphToEdges H)).card := by
    refine Finset.card_bij (fun w _ => ({u, w} : Finset (Fin v))) ?_ ?_ ?_
    · intro w hw
      have hadj : H.Adj u w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨(mem_graphToEdges_pair H u w).mpr hadj, Finset.mem_insert_self u {w}⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have h1 : H.Adj u w₁ := (Finset.mem_filter.mp hw₁).2
      have h2 : H.Adj u w₂ := (Finset.mem_filter.mp hw₂).2
      have hw1 : w₁ ∈ ({u, w₂} : Finset (Fin v)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
      rcases Finset.mem_insert.mp hw1 with hEq1 | hEq2
      · exact (H.ne_of_adj h1 hEq1.symm).elim
      · exact Finset.mem_singleton.mp hEq2
    · intro e he
      obtain ⟨heH, hu⟩ := Finset.mem_filter.mp he
      simp only [graphToEdges, Finset.mem_filter] at heH
      obtain ⟨_, x, y, _, rfl, hadj⟩ := heH
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      · have hyu : y = u := (Finset.mem_singleton.mp hu').symm
        subst hyu
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, Finset.pair_comm y x⟩
  rw [hcard]

private lemma three_le_v_of_maxDeg {v : ℕ} (H : SimpleGraph (Fin v))
    (hdeg : Audit.A4253s3.HasMaxDegAtLeastTwo H) : 3 ≤ v := by
  obtain ⟨u, hu⟩ := hdeg
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hu)
  have h1 : H.Adj u w₁ := (Finset.mem_filter.mp hw₁).2
  have h2 : H.Adj u w₂ := (Finset.mem_filter.mp hw₂).2
  have h3 : ({u, w₁, w₂} : Finset (Fin v)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨H.ne_of_adj h1, H.ne_of_adj h2⟩
  have hle : ({u, w₁, w₂} : Finset (Fin v)).card ≤ (Finset.univ : Finset (Fin v)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simpa [h3] using hle

private lemma density_eq_m2_gen {v : ℕ} (H : SimpleGraph (Fin v)) (E : Finset (Finset (Fin v)))
    (hHE : graphToEdges H = E) (hv : 3 ≤ v)
    (dec1 : DecidablePred (fun V : Finset (Fin v) => 2 < V.card))
    (dec2 : ∀ V : Finset (Fin v), DecidablePred (fun e : Finset (Fin v) => e ⊆ V)) :
    sSup ((fun x : Finset (Fin v) × Finset (Finset (Fin v)) =>
        ((x.2.card : ℝ) - 1) / ((x.1.card : ℝ) - ((2 : ℕ) : ℝ))) ''
      ((((@Finset.filter _ _ dec1 ((Finset.univ : Finset (Fin v)).powerset)).biUnion
        (fun V => ((@Finset.filter _ _ (dec2 V) E).powerset).image (fun S => (V, S)))) :
        Finset _) : Set _)) =
      Audit.A4253s3.m2 H := by
  subst hHE
  unfold Audit.A4253s3.m2
  set A : Set ℝ :=
    (((Finset.univ.filter (fun S : Finset (Fin v) => 3 ≤ S.card)).image
      (fun S => ((Audit.A4253s3.inducedEdgeCount H S : ℝ) - 1) / ((S.card : ℝ) - 2))) : Set ℝ)
  set B : Set ℝ :=
    (fun x : Finset (Fin v) × Finset (Finset (Fin v)) =>
        ((x.2.card : ℝ) - 1) / ((x.1.card : ℝ) - ((2 : ℕ) : ℝ))) ''
      ((((@Finset.filter _ _ dec1 ((Finset.univ : Finset (Fin v)).powerset)).biUnion
        (fun V => ((@Finset.filter _ _ (dec2 V) (graphToEdges H)).powerset).image (fun S => (V, S)))) :
        Finset _) : Set _)
  have hAne : A.Nonempty := by
    refine ⟨((Audit.A4253s3.inducedEdgeCount H Finset.univ : ℝ) - 1) /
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
    have hScard : (S.card : ℝ) ≤ (Audit.A4253s3.inducedEdgeCount H V : ℝ) := by
      rw [inducedEdgeCount_eq H V (dec2 V)]
      exact_mod_cast Finset.card_le_card hS'
    have hle : ((S.card : ℝ) - 1) / ((V.card : ℝ) - ((2 : ℕ) : ℝ)) ≤
        ((Audit.A4253s3.inducedEdgeCount H V : ℝ) - 1) / ((V.card : ℝ) - 2) := by
      norm_num
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hV2pos)
    have hmemA : ((Audit.A4253s3.inducedEdgeCount H V : ℝ) - 1) / ((V.card : ℝ) - 2) ∈ A := by
      simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨V, hV3, rfl⟩
    exact hle.trans (le_csSup hAbf hmemA)
  · exact csSup_le_csSup hBbf hAne hAsubB

private lemma containsCopy_iff {v n : ℕ} (H : SimpleGraph (Fin v)) (G : SimpleGraph (Fin n)) :
    Audit.A4253s3.ContainsCopy H G ↔
      ∃ f : Fin v ↪ Fin n,
        (graphToEdges H).map ⟨Finset.map f, Finset.map_injective f⟩ ⊆ graphToEdges G := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    simp only [graphToEdges, Finset.mem_filter] at he'
    obtain ⟨_, x, y, _, rfl, hadj⟩ := he'
    have hmap : Finset.map f {x, y} = {f x, f y} := by ext z; simp
    simpa [hmap] using (mem_graphToEdges_pair G (f x) (f y)).mpr (hf x y hadj)
  · rintro ⟨f, hf⟩
    refine ⟨f, fun x y hadj => ?_⟩
    have he : ({x, y} : Finset (Fin v)) ∈ graphToEdges H :=
      (mem_graphToEdges_pair H x y).mpr hadj
    have hmem : Finset.map f {x, y} ∈ graphToEdges G :=
      hf (Finset.mem_map.mpr ⟨{x, y}, he, rfl⟩)
    have hmap : Finset.map f {x, y} = {f x, f y} := by ext z; simp
    rw [hmap, mem_graphToEdges_pair] at hmem
    exact hmem

private lemma exSubgraph_eq_gen {v n : ℕ} (H : SimpleGraph (Fin v)) (EH : Finset (Finset (Fin v)))
    (hHE : graphToEdges H = EH) (G : SimpleGraph (Fin n))
    (dec : DecidablePred (fun J : Finset (Finset (Fin n)) =>
      ∀ f : Fin v ↪ Fin n, ¬ EH.map ⟨Finset.map f, Finset.map_injective f⟩ ⊆ J)) :
    Audit.A4253s3.exSubgraph H G =
      (@Finset.filter _ _ dec (graphToEdges G).powerset).sup Finset.card := by
  subst hHE
  unfold Audit.A4253s3.exSubgraph
  apply le_antisymm
  · refine Finset.sup_le fun J hJ => ?_
    obtain ⟨hJG, hfree⟩ := (Finset.mem_filter.mp hJ).2
    have hsub : graphToEdges J ⊆ graphToEdges G := by
      intro e he
      simp only [graphToEdges, Finset.mem_filter] at he
      obtain ⟨_, x, y, _, rfl, hadj⟩ := he
      exact (mem_graphToEdges_pair G x y).mpr (hJG hadj)
    have hmem : graphToEdges J ∈ @Finset.filter _ _ dec (graphToEdges G).powerset := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hsub, fun f hf => hfree ((containsCopy_iff H J).mpr ⟨f, hf⟩)⟩
    rw [edgeFinset_card_eq_graphToEdges_card J]
    exact Finset.le_sup (f := Finset.card) hmem
  · refine Finset.sup_le fun E hE => ?_
    obtain ⟨hEpow, hfree⟩ := Finset.mem_filter.mp hE
    have hEG : E ⊆ graphToEdges G := Finset.mem_powerset.mp hEpow
    have hE2 : E ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
      hEG.trans (graphToEdges_subset G)
    let J := edgesToGraph E
    have hJE : graphToEdges J = E := graphToEdges_edgesToGraph hE2
    have hJG : J ≤ G := fun x y hadj =>
      (mem_graphToEdges_pair G x y).mp (hEG (hJE ▸ (mem_graphToEdges_pair J x y).mpr hadj))
    have hJfree : ¬ Audit.A4253s3.ContainsCopy H J := by
      intro hcopy
      obtain ⟨f, hf⟩ := (containsCopy_iff H J).mp hcopy
      rw [hJE] at hf
      exact hfree f hf
    have hmem : J ∈ Finset.univ.filter (fun J : SimpleGraph (Fin n) =>
        J ≤ G ∧ ¬ Audit.A4253s3.ContainsCopy H J) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJG, hJfree⟩
    have hcard : E.card = J.edgeFinset.card := by
      rw [edgeFinset_card_eq_graphToEdges_card J, hJE]
    rw [hcard]
    exact Finset.le_sup (f := fun J : SimpleGraph (Fin n) => J.edgeFinset.card) hmem

private lemma probGnp_eq {n : ℕ} (p : ℝ)
    (P : SimpleGraph (Fin n) → Prop)
    (Q : Finset (Finset (Fin n)) → Prop)
    (hPQ : ∀ G : SimpleGraph (Fin n), P G ↔ Q (graphToEdges G))
    (dec : DecidablePred Q) :
    Audit.A4253s3.probGnp n p P =
      ∑ E ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset,
        @ite ℝ (Q E) (dec E)
          (p ^ E.card * (1 - p) ^ (((Finset.univ : Finset (Fin n)).powersetCard 2).card - E.card))
          0 := by
  unfold Audit.A4253s3.probGnp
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

theorem solution : Audit.A4253.claim_3 ↔ Audit.A4253s3.claim_1 := by
  constructor
  · intro h v H hdeg δ hδ0 hδ1
    have hv : 3 ≤ v := three_le_v_of_maxDeg H hdeg
    have hch := chi_eq_bmsChromatic H
    have hδ1' : δ < 1 / ((((sInf {k : ℕ | ∃ f : Fin v → Fin k,
        ∀ e ∈ graphToEdges H, Set.InjOn f (e : Set (Fin v))} : ℕ) : ℝ)) - 1) := by
      rwa [← hch]
    obtain ⟨c, hc, hlim⟩ := h v (graphToEdges H) (graphToEdges_subset H)
      ((hasMaxDeg_iff_gen H (graphToEdges H) rfl _).mp hdeg) δ hδ0 hδ1'
    refine ⟨c, hc, fun p hp hup => ?_⟩
    have h1 := hlim p hp (by
      filter_upwards [hup] with n hn
      have hEq : (n : ℝ) ^ (-1 / Audit.A4253s3.m2 H) = (n : ℝ) ^ (-(1 / Audit.A4253s3.m2 H)) := by
        rw [neg_div]
      exact (congrArg (fun d => p n ≤ c * (n : ℝ) ^ (-1 / d))
        (density_eq_m2_gen H (graphToEdges H) rfl hv _ _)).mpr (by rwa [hEq]))
    exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 1))
      (funext fun n => probGnp_eq (p n) _ _ (fun G =>
        (congrArg₂ (fun (k : ℕ) (e : ℕ) =>
            (1 - 1 / ((k : ℝ) - 1) + δ) * (Nat.choose n 2 : ℝ) * p n < (e : ℝ))
          hch (exSubgraph_eq_gen H (graphToEdges H) rfl G _)).to_iff) _)).mpr h1
  · intro h v E hE hdeg δ hδ0 hδ1
    let H := edgesToGraph E
    have hHE : graphToEdges H = E := graphToEdges_edgesToGraph hE
    have hdeg' : Audit.A4253s3.HasMaxDegAtLeastTwo H :=
      (hasMaxDeg_iff_gen H E hHE _).mpr hdeg
    have hv : 3 ≤ v := three_le_v_of_maxDeg H hdeg'
    have hch : Audit.A4253s3.chi H =
        sInf {k : ℕ | ∃ f : Fin v → Fin k, ∀ e ∈ E, Set.InjOn f (e : Set (Fin v))} := by
      rw [chi_eq_bmsChromatic H, hHE]
    have hδ1' : δ < 1 / ((Audit.A4253s3.chi H : ℝ) - 1) := by
      rwa [hch]
    obtain ⟨c, hc, hlim⟩ := h v H hdeg' δ hδ0 hδ1'
    refine ⟨c, hc, fun p hp hup => ?_⟩
    have h1 := hlim p hp (by
      filter_upwards [hup] with n hn
      have hEq : (n : ℝ) ^ (-1 / Audit.A4253s3.m2 H) = (n : ℝ) ^ (-(1 / Audit.A4253s3.m2 H)) := by
        rw [neg_div]
      rw [← hEq]
      exact (congrArg (fun d => p n ≤ c * (n : ℝ) ^ (-1 / d))
        (density_eq_m2_gen H E hHE hv _ _)).mp hn)
    exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 1))
      (funext fun n => probGnp_eq (p n) _ _ (fun G =>
        (congrArg₂ (fun (k : ℕ) (e : ℕ) =>
            (1 - 1 / ((k : ℝ) - 1) + δ) * (Nat.choose n 2 : ℝ) * p n < (e : ℝ))
          hch (exSubgraph_eq_gen H E hHE G _)).to_iff) _)).mp h1

end Sub.S6425
