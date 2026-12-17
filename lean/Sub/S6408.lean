import Audit.A4253
import Audit.A4253s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6408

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
    Audit.A4253s10.inducedEdgeCount H S =
      (@Finset.filter _ _ dec (graphToEdges H)).card := by
  unfold Audit.A4253s10.inducedEdgeCount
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
    Audit.A4253s10.chi H =
      sInf {k : ℕ | ∃ f : Fin v → Fin k, ∀ e ∈ graphToEdges H, Set.InjOn f (e : Set (Fin v))} := by
  unfold Audit.A4253s10.chi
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

private lemma three_le_v_of_three_le_chi {v : ℕ} (H : SimpleGraph (Fin v))
    (hchi : 3 ≤ Audit.A4253s10.chi H) : 3 ≤ v := by
  by_contra hlt
  have hv : v < 3 := by omega
  have hmem : v ∈ {k : ℕ | ∃ col : Fin v → Fin k, ∀ x y : Fin v, H.Adj x y → col x ≠ col y} :=
    ⟨id, fun x y hadj hEq => H.ne_of_adj hadj hEq⟩
  have hle : Audit.A4253s10.chi H ≤ v := Nat.sInf_le hmem
  omega

private lemma density_eq_m2_gen {v : ℕ} (H : SimpleGraph (Fin v)) (E : Finset (Finset (Fin v)))
    (hHE : graphToEdges H = E) (hv : 3 ≤ v)
    (dec1 : DecidablePred (fun V : Finset (Fin v) => 2 < V.card))
    (dec2 : ∀ V : Finset (Fin v), DecidablePred (fun e : Finset (Fin v) => e ⊆ V)) :
    sSup ((fun x : Finset (Fin v) × Finset (Finset (Fin v)) =>
        ((x.2.card : ℝ) - 1) / ((x.1.card : ℝ) - ((2 : ℕ) : ℝ))) ''
      ((((@Finset.filter _ _ dec1 ((Finset.univ : Finset (Fin v)).powerset)).biUnion
        (fun V => ((@Finset.filter _ _ (dec2 V) E).powerset).image (fun S => (V, S)))) :
        Finset _) : Set _)) =
      Audit.A4253s10.m2 H := by
  subst hHE
  unfold Audit.A4253s10.m2
  set A : Set ℝ :=
    (((Finset.univ.filter (fun S : Finset (Fin v) => 3 ≤ S.card)).image
      (fun S => ((Audit.A4253s10.inducedEdgeCount H S : ℝ) - 1) / ((S.card : ℝ) - 2))) : Set ℝ)
  set B : Set ℝ :=
    (fun x : Finset (Fin v) × Finset (Finset (Fin v)) =>
        ((x.2.card : ℝ) - 1) / ((x.1.card : ℝ) - ((2 : ℕ) : ℝ))) ''
      ((((@Finset.filter _ _ dec1 ((Finset.univ : Finset (Fin v)).powerset)).biUnion
        (fun V => ((@Finset.filter _ _ (dec2 V) (graphToEdges H)).powerset).image (fun S => (V, S)))) :
        Finset _) : Set _)
  have hAne : A.Nonempty := by
    refine ⟨((Audit.A4253s10.inducedEdgeCount H Finset.univ : ℝ) - 1) /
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
    have hScard : (S.card : ℝ) ≤ (Audit.A4253s10.inducedEdgeCount H V : ℝ) := by
      rw [inducedEdgeCount_eq H V (dec2 V)]
      exact_mod_cast Finset.card_le_card hS'
    have hle : ((S.card : ℝ) - 1) / ((V.card : ℝ) - ((2 : ℕ) : ℝ)) ≤
        ((Audit.A4253s10.inducedEdgeCount H V : ℝ) - 1) / ((V.card : ℝ) - 2) := by
      norm_num
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hV2pos)
    have hmemA : ((Audit.A4253s10.inducedEdgeCount H V : ℝ) - 1) / ((V.card : ℝ) - 2) ∈ A := by
      simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨V, hV3, rfl⟩
    exact hle.trans (le_csSup hAbf hmemA)
  · exact csSup_le_csSup hBbf hAne hAsubB

private lemma containsCopy_iff {v n : ℕ} (H : SimpleGraph (Fin v)) (G : SimpleGraph (Fin n)) :
    Audit.A4253s10.ContainsCopy H G ↔
      ∃ f : Fin v ↪ Fin n,
        (graphToEdges H).map ⟨Finset.map f, Finset.map_injective f⟩ ⊆ graphToEdges G := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    simp only [graphToEdges, Finset.mem_filter] at he'
    obtain ⟨_, x, y, _, rfl, hadj⟩ := he'
    have hmap : Finset.map f {x, y} = {f x, f y} := by
      ext z; simp
    simpa [hmap] using (mem_graphToEdges_pair G (f x) (f y)).mpr (hf x y hadj)
  · rintro ⟨f, hf⟩
    refine ⟨f, fun x y hadj => ?_⟩
    have he : ({x, y} : Finset (Fin v)) ∈ graphToEdges H :=
      (mem_graphToEdges_pair H x y).mpr hadj
    have hmem : Finset.map f {x, y} ∈ graphToEdges G :=
      hf (Finset.mem_map.mpr ⟨{x, y}, he, rfl⟩)
    have hmap : Finset.map f {x, y} = {f x, f y} := by
      ext z; simp
    rw [hmap, mem_graphToEdges_pair] at hmem
    exact hmem

private lemma probGnmHFree_eq_gen {v : ℕ} (H : SimpleGraph (Fin v)) (E : Finset (Finset (Fin v)))
    (hHE : graphToEdges H = E) (n m : ℕ)
    (dec : DecidablePred (fun G : Finset (Finset (Fin n)) =>
      (∀ f : Fin v ↪ Fin n,
        ¬ E.map ⟨Finset.map f, Finset.map_injective f⟩ ⊆ G) ∧ True)) :
    Audit.A4253s10.probGnmHFree H n m =
      ((@Finset.filter _ _ dec
          (((Finset.univ : Finset (Fin n)).powersetCard 2).powersetCard m)).card : ℝ) /
        ((n.choose 2).choose m : ℝ) := by
  subst hHE
  unfold Audit.A4253s10.probGnmHFree
  have hnum :
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        G.edgeFinset.card = m ∧ ¬ Audit.A4253s10.ContainsCopy H G)).card =
      (@Finset.filter _ _ dec
        (((Finset.univ : Finset (Fin n)).powersetCard 2).powersetCard m)).card := by
    refine Finset.card_bij (fun G _ => graphToEdges G) ?_ ?_ ?_
    · intro G hG
      obtain ⟨hcard, hfree⟩ := (Finset.mem_filter.mp hG).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨graphToEdges_subset G, ?_⟩, ?_, trivial⟩
      · rw [← edgeFinset_card_eq_graphToEdges_card, hcard]
      · intro f hf
        exact hfree ((containsCopy_iff H G).mpr ⟨f, hf⟩)
    · intro G₁ _ G₂ _ hEq
      rw [← edgesToGraph_graphToEdges G₁, ← edgesToGraph_graphToEdges G₂, hEq]
    · intro E' hE'
      obtain ⟨hEm, hfree, _⟩ := Finset.mem_filter.mp hE'
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hEm
      refine ⟨edgesToGraph E', ?_, graphToEdges_edgesToGraph hsub⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [edgeFinset_card_eq_graphToEdges_card, graphToEdges_edgesToGraph hsub, hcard]
      · intro hcopy
        obtain ⟨f, hf⟩ := (containsCopy_iff H (edgesToGraph E')).mp hcopy
        rw [graphToEdges_edgesToGraph hsub] at hf
        exact hfree f hf
  have hden :
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = m)).card =
        (n.choose 2).choose m := by
    have hbij :
        (Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = m)).card =
          (((Finset.univ : Finset (Fin n)).powersetCard 2).powersetCard m).card := by
      refine Finset.card_bij (fun G _ => graphToEdges G) ?_ ?_ ?_
      · intro G hG
        rw [Finset.mem_powersetCard]
        exact ⟨graphToEdges_subset G, by
          rw [← edgeFinset_card_eq_graphToEdges_card]
          exact (Finset.mem_filter.mp hG).2⟩
      · intro G₁ _ G₂ _ hEq
        rw [← edgesToGraph_graphToEdges G₁, ← edgesToGraph_graphToEdges G₂, hEq]
      · intro E' hE'
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE'
        refine ⟨edgesToGraph E', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          graphToEdges_edgesToGraph hsub⟩
        rw [edgeFinset_card_eq_graphToEdges_card, graphToEdges_edgesToGraph hsub, hcard]
    rw [hbij, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hnum, hden]

theorem solution : Audit.A4253.claim_10 ↔ Audit.A4253s10.claim_1 := by
  constructor
  · intro h v H hchi ε hε
    have hv : 3 ≤ v := three_le_v_of_three_le_chi H hchi
    have hchi' : 3 ≤ sInf {k : ℕ | ∃ f : Fin v → Fin k,
        ∀ e ∈ graphToEdges H, Set.InjOn f (e : Set (Fin v))} := by
      rwa [← chi_eq_bmsChromatic H]
    obtain ⟨C, hC, N, hN⟩ := h v (graphToEdges H) (graphToEdges_subset H) hchi' ε hε
    refine ⟨max C 3, max N 4, lt_of_lt_of_le hC (le_max_left C 3), fun n hn m hm1 hm2 => ?_⟩
    have hnN : N ≤ n := (le_max_left N 4).trans hn
    have hn4 : 4 ≤ n := (le_max_right N 4).trans hn
    have hCmax : C ≤ max C 3 := le_max_left C 3
    have h3max : (3 : ℝ) ≤ max C 3 := le_max_right C 3
    have hm_le_choose : m ≤ n.choose 2 := by
      have hm3 : (m : ℝ) ≤ (n : ℝ) ^ 2 / 3 :=
        hm2.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) h3max)
      have h3m : 3 * m ≤ n * n := by
        have h' : (3 : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
        exact_mod_cast (show (3 * m : ℝ) ≤ (n * n : ℝ) by simpa [sq] using h')
      have hchoose : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
      rw [hchoose]
      have h2n : 2 * (n * n) ≤ 3 * (n * (n - 1)) := by
        have : n = (n - 1) + 1 := by omega
        nlinarith
      omega
    have hm1' : C * (n : ℝ) ^ (2 - 1 / Audit.A4253s10.m2 H) ≤ (m : ℝ) := by
      have hpow : 0 ≤ (n : ℝ) ^ (2 - 1 / Audit.A4253s10.m2 H) :=
        Real.rpow_nonneg (Nat.cast_nonneg n) _
      exact (mul_le_mul_of_nonneg_right hCmax hpow).trans hm1
    have hm2' : (m : ℝ) ≤ (n : ℝ) ^ 2 / C :=
      hm2.trans (div_le_div_of_nonneg_left (by positivity) hC hCmax)
    have hres := hN n hnN m hm_le_choose
      ((congrArg (fun d => C * (n : ℝ) ^ (2 - 1 / d) ≤ (m : ℝ))
        (density_eq_m2_gen H (graphToEdges H) rfl hv _ _)).mpr hm1') hm2'
    obtain ⟨h1, h2⟩ := hres
    refine ⟨?_, ?_⟩
    · exact (congrArg₂ (fun (k : ℕ) (q : ℝ) => (((k : ℝ) - 2) / ((k : ℝ) - 1) - ε) ^ m ≤ q)
        (chi_eq_bmsChromatic H) (probGnmHFree_eq_gen H (graphToEdges H) rfl n m _)).mpr h1
    · exact (congrArg₂ (fun (k : ℕ) (q : ℝ) => q ≤ (((k : ℝ) - 2) / ((k : ℝ) - 1) + ε) ^ m)
        (chi_eq_bmsChromatic H) (probGnmHFree_eq_gen H (graphToEdges H) rfl n m _)).mpr h2
  · intro h v E hE hchi ε hε
    let H := edgesToGraph E
    have hHE : graphToEdges H = E := graphToEdges_edgesToGraph hE
    have hch : Audit.A4253s10.chi H =
        sInf {k : ℕ | ∃ f : Fin v → Fin k, ∀ e ∈ E, Set.InjOn f (e : Set (Fin v))} := by
      rw [chi_eq_bmsChromatic H, hHE]
    have hchi' : 3 ≤ Audit.A4253s10.chi H := by
      rw [hch]
      exact hchi
    have hv : 3 ≤ v := three_le_v_of_three_le_chi H hchi'
    obtain ⟨C, N, hC, hN⟩ := h v H hchi' ε hε
    refine ⟨C, hC, N, fun n hn m _ hm1 hm2 => ?_⟩
    have hm1' : C * (n : ℝ) ^ (2 - 1 / Audit.A4253s10.m2 H) ≤ (m : ℝ) :=
      (congrArg (fun d => C * (n : ℝ) ^ (2 - 1 / d) ≤ (m : ℝ))
        (density_eq_m2_gen H E hHE hv _ _)).mp hm1
    obtain ⟨h1, h2⟩ := hN n hn m hm1' hm2
    refine ⟨?_, ?_⟩
    · exact (congrArg₂ (fun (k : ℕ) (q : ℝ) => (((k : ℝ) - 2) / ((k : ℝ) - 1) - ε) ^ m ≤ q)
        hch (probGnmHFree_eq_gen H E hHE n m _)).mp h1
    · exact (congrArg₂ (fun (k : ℕ) (q : ℝ) => q ≤ (((k : ℝ) - 2) / ((k : ℝ) - 1) + ε) ^ m)
        hch (probGnmHFree_eq_gen H E hHE n m _)).mp h2

end Sub.S6408
