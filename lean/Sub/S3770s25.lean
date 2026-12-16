import Mathlib
import Audit.A3770
import Audit.A3770s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s25

private lemma paperMaxDegree_eq_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Audit.A3770s25.paperMaxDegree G = G.maxDegree := by
  apply le_antisymm
  · exact Finset.sup_le fun v _ => G.degree_le_maxDegree v
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact Finset.le_sup (f := fun u => G.degree u) (Finset.mem_univ v)

private lemma paperMinDegree_eq_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Audit.A3770s25.paperMinDegree G = G.minDegree := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  · apply Finset.le_min'
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨v, -, rfl⟩
    exact G.minDegree_le_degree v

private lemma card_high_add_card_low {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hgap : G.maxDegree = G.minDegree + 1) :
    (Finset.univ.filter fun v : V => G.degree v = G.maxDegree).card +
      (Finset.univ.filter fun v : V => G.degree v = G.minDegree).card = Fintype.card V := by
  classical
  have hunion :
      (Finset.univ.filter fun v : V => G.degree v = G.maxDegree) ∪
        (Finset.univ.filter fun v : V => G.degree v = G.minDegree) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h1 := G.minDegree_le_degree v
    have h2 := G.degree_le_maxDegree v
    omega
  have hdisj :
      Disjoint (Finset.univ.filter fun v : V => G.degree v = G.maxDegree)
        (Finset.univ.filter fun v : V => G.degree v = G.minDegree) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

private lemma card_filter_eq_one_iff_exists_unique {V : Type*} [Fintype V]
    (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = 1 ↔ ∃! v : V, p v := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, ?_⟩
    · have : v ∈ Finset.univ.filter p := by rw [hv]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp this).2
    · intro u hu
      have : u ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hv, Finset.mem_singleton] at this
      exact this
  · rintro ⟨v, hv, huniq⟩
    refine ⟨v, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hu => huniq u hu, fun hu => hu ▸ hv⟩

private lemma subregular_to_paper {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hsub : Audit.A3770.subregular G) :
    Audit.A3770s25.paperIsIrregular G ∧ Audit.A3770s25.paperIsSubregular G := by
  rcases hsub with ⟨hgap, hcard⟩
  unfold Audit.A3770.gapOne at hgap
  have hmax : Audit.A3770s25.paperMaxDegree G = G.maxDegree := paperMaxDegree_eq_maxDegree G
  have hmin : Audit.A3770s25.paperMinDegree G = G.minDegree := paperMinDegree_eq_minDegree G
  have hirr : Audit.A3770s25.paperIsIrregular G := by
    obtain ⟨vmax, hvmax⟩ := G.exists_maximal_degree_vertex
    obtain ⟨vmin, hvmin⟩ := G.exists_minimal_degree_vertex
    refine ⟨vmax, vmin, ?_⟩
    omega
  refine ⟨hirr, ?_, ?_⟩
  · rw [hmax, hmin, hgap]
    omega
  · have hsum := card_high_add_card_low G hgap
    rcases hcard with hhigh | hlow
    · have hhigh' : (Finset.univ.filter fun v : V => G.degree v = G.maxDegree).card = 1 := by
        simpa [Audit.A3770.high] using hhigh
      have h1 : ∃! v : V, G.degree v = G.maxDegree := by
        rw [← card_filter_eq_one_iff_exists_unique]
        exact hhigh'
      rcases h1 with ⟨v, hv, huniq⟩
      refine ⟨v, fun u w hu hw => ?_⟩
      have hu_lt : G.degree u ≠ G.maxDegree := fun h => hu (huniq u h)
      have hw_lt : G.degree w ≠ G.maxDegree := fun h => hw (huniq w h)
      have hu1 := G.minDegree_le_degree u
      have hu2 := G.degree_le_maxDegree u
      have hw1 := G.minDegree_le_degree w
      have hw2 := G.degree_le_maxDegree w
      omega
    · have hhigh_eq : (Audit.A3770.high G).card =
          (Finset.univ.filter fun v : V => G.degree v = G.maxDegree).card := by
        simp [Audit.A3770.high]
      have hlow_card :
          (Finset.univ.filter fun v : V => G.degree v = G.minDegree).card = 1 := by
        omega
      have h1 : ∃! v : V, G.degree v = G.minDegree := by
        rw [← card_filter_eq_one_iff_exists_unique]
        exact hlow_card
      rcases h1 with ⟨v, hv, huniq⟩
      refine ⟨v, fun u w hu hw => ?_⟩
      have hu_gt : G.degree u ≠ G.minDegree := fun h => hu (huniq u h)
      have hw_gt : G.degree w ≠ G.minDegree := fun h => hw (huniq w h)
      have hu1 := G.minDegree_le_degree u
      have hu2 := G.degree_le_maxDegree u
      have hw1 := G.minDegree_le_degree w
      have hw2 := G.degree_le_maxDegree w
      omega

private lemma paper_to_subregular {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hirr : Audit.A3770s25.paperIsIrregular G)
    (hsub : Audit.A3770s25.paperIsSubregular G) :
    (G.maxDegree = G.minDegree + 1 ∧
      ((Finset.univ.filter fun x : V => G.degree x = G.maxDegree).card = 1 ∨
        Fintype.card V - (Finset.univ.filter fun x : V => G.degree x = G.maxDegree).card = 1)) ∧
      ((∃! v : V, G.degree v = Audit.A3770s25.paperMaxDegree G) ∨
        (∃! v : V, G.degree v = Audit.A3770s25.paperMinDegree G)) := by
  have hmax : Audit.A3770s25.paperMaxDegree G = G.maxDegree := paperMaxDegree_eq_maxDegree G
  have hmin : Audit.A3770s25.paperMinDegree G = G.minDegree := paperMinDegree_eq_minDegree G
  rcases hsub with ⟨hgap0, ⟨v, hv⟩⟩
  rw [hmax, hmin] at hgap0
  have hgap : G.maxDegree = G.minDegree + 1 := by omega
  rcases hirr with ⟨u0, w0, huw⟩
  have hne : ∃ u : V, u ≠ v ∧ G.degree u ≠ G.degree v := by
    by_cases hu0 : u0 = v
    · subst hu0
      exact ⟨w0, fun h => huw (h ▸ rfl), fun h => huw h.symm⟩
    · by_cases hw0 : w0 = v
      · subst hw0
        exact ⟨u0, hu0, huw⟩
      · exfalso
        exact huw (hv u0 w0 hu0 hw0)
  rcases hne with ⟨u1, hu1_ne, hu1_deg⟩
  have hconst : ∀ u : V, u ≠ v → G.degree u = G.degree u1 := fun u hu => hv u u1 hu hu1_ne
  have hdeg_v_cases : G.degree v = G.maxDegree ∨ G.degree v = G.minDegree := by
    have h1 := G.minDegree_le_degree v
    have h2 := G.degree_le_maxDegree v
    omega
  have hdeg_u1_cases : G.degree u1 = G.maxDegree ∨ G.degree u1 = G.minDegree := by
    have h1 := G.minDegree_le_degree u1
    have h2 := G.degree_le_maxDegree u1
    omega
  have hsum := card_high_add_card_low G hgap
  rcases hdeg_v_cases with hv_max | hv_min
  · have hu1_min : G.degree u1 = G.minDegree := by omega
    have huniq_max : ∃! x : V, G.degree x = G.maxDegree := by
      refine ⟨v, hv_max, fun x hx => ?_⟩
      by_contra hxv
      have := hconst x hxv
      omega
    have hhigh_card : (Finset.univ.filter fun x : V => G.degree x = G.maxDegree).card = 1 := by
      rw [card_filter_eq_one_iff_exists_unique]
      exact huniq_max
    refine ⟨⟨hgap, Or.inl hhigh_card⟩, Or.inl ?_⟩
    rw [hmax]
    exact huniq_max
  · have hu1_max : G.degree u1 = G.maxDegree := by omega
    have huniq_min : ∃! x : V, G.degree x = G.minDegree := by
      refine ⟨v, hv_min, fun x hx => ?_⟩
      by_contra hxv
      have := hconst x hxv
      omega
    have hlow_card : (Finset.univ.filter fun x : V => G.degree x = G.minDegree).card = 1 := by
      rw [card_filter_eq_one_iff_exists_unique]
      exact huniq_min
    have hhigh_card :
        Fintype.card V - (Finset.univ.filter fun x : V => G.degree x = G.maxDegree).card = 1 := by
      omega
    refine ⟨⟨hgap, Or.inr hhigh_card⟩, Or.inr ?_⟩
    rw [hmin]
    exact huniq_min

private lemma equiv_graph_props {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype W] [Nonempty W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) :
    let G' : SimpleGraph W := G.comap e.symm
    (∀ w : W, G'.degree w = G.degree (e.symm w)) ∧
    G'.maxDegree = G.maxDegree ∧
    G'.minDegree = G.minDegree ∧
    (Finset.univ.filter fun w : W => G'.degree w = G'.maxDegree).card =
      (Finset.univ.filter fun v : V => G.degree v = G.maxDegree).card ∧
    G'.edgeFinset.card = G.edgeFinset.card := by
  classical
  intro G'
  have hdeg : ∀ w : W, G'.degree w = G.degree (e.symm w) := by
    intro w
    have hnb : G'.neighborFinset w = (G.neighborFinset (e.symm w)).map e.toEmbedding := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply,
        SimpleGraph.comap_adj, G']
      constructor
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [e.symm_apply_apply] using hy
    unfold SimpleGraph.degree
    rw [hnb, Finset.card_map]
  have hmax : G'.maxDegree = G.maxDegree := by
    apply le_antisymm
    · apply G'.maxDegree_le_of_forall_degree_le
      intro w
      rw [hdeg w]
      exact G.degree_le_maxDegree _
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv, ← e.symm_apply_apply v, ← hdeg (e v)]
      exact G'.degree_le_maxDegree (e v)
  have hmin : G'.minDegree = G.minDegree := by
    apply le_antisymm
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv, ← e.symm_apply_apply v, ← hdeg (e v)]
      exact G'.minDegree_le_degree (e v)
    · exact G'.le_minDegree_of_forall_le_degree _ fun w => by
        rw [hdeg w]
        exact G.minDegree_le_degree _
  have hhigh :
      (Finset.univ.filter fun w : W => G'.degree w = G'.maxDegree).card =
        (Finset.univ.filter fun v : V => G.degree v = G.maxDegree).card := by
    have hset :
        (Finset.univ.filter fun w : W => G'.degree w = G'.maxDegree) =
          (Finset.univ.filter fun v : V => G.degree v = G.maxDegree).map e.toEmbedding := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        rw [← hdeg w, ← hmax]
        exact hw
      · rintro ⟨v, hv, rfl⟩
        rw [hdeg (e v), e.symm_apply_apply v, hmax]
        exact hv
    rw [hset, Finset.card_map]
  have hedge : G'.edgeFinset.card = G.edgeFinset.card := by
    have h1 := G'.sum_degrees_eq_twice_card_edges
    have h2 := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ w : W, G'.degree w = ∑ v : V, G.degree v := by
      calc ∑ w : W, G'.degree w
          = ∑ w : W, G.degree (e.symm w) := Finset.sum_congr rfl fun w _ => hdeg w
        _ = ∑ v : V, G.degree v := Equiv.sum_comp e.symm (fun v => G.degree v)
    omega
  exact ⟨hdeg, hmax, hmin, hhigh, hedge⟩

theorem solution : Audit.A3770.claim_25 ↔ Audit.A3770s25.claim_1 := by
  constructor
  · intro h V _ _ _ G _ hcard hirr hsub
    obtain ⟨hsub_G, huniq⟩ := paper_to_subregular G hirr hsub
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    letI : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.arbitrary V)⟩
    obtain ⟨_, hmax, hmin, hhigh, hedge⟩ := equiv_graph_props G e
    have hcard' : 4 ≤ Fintype.card (Fin (Fintype.card V)) := by
      simpa [Fintype.card_fin] using hcard
    have hsub' : Audit.A3770.subregular G' := by
      rcases hsub_G with ⟨hgap, hhigh_or⟩
      refine ⟨?_, ?_⟩
      · unfold Audit.A3770.gapOne
        rw [hmax, hmin]
        exact hgap
      · have hhigh_eq : (Audit.A3770.high G').card =
            (Finset.univ.filter fun w : Fin (Fintype.card V) => G'.degree w = G'.maxDegree).card := by
          simp [Audit.A3770.high]
        rw [hhigh_eq, hhigh, Fintype.card_fin]
        exact hhigh_or
    obtain ⟨hmin_ge, hedge_gt⟩ := h (Fin (Fintype.card V)) G' hcard' hsub'
    refine ⟨huniq, ?_, ?_⟩
    · rw [paperMinDegree_eq_minDegree, ← hmin]
      exact hmin_ge
    · rw [← hedge]
      simpa [Fintype.card_fin] using hedge_gt
  · intro h V _ _ _ G _ hcard hsub
    obtain ⟨hirr, hsub_p⟩ := subregular_to_paper G hsub
    let e : V ≃ ULift V := Equiv.ulift.symm
    let G' : SimpleGraph (ULift V) := G.comap e.symm
    obtain ⟨hdeg, hmax, hmin, _, hedge⟩ := equiv_graph_props G e
    have hcard' : 4 ≤ Fintype.card (ULift V) := by
      simpa [Fintype.card_ulift] using hcard
    have hirr' : Audit.A3770s25.paperIsIrregular G' := by
      rcases hirr with ⟨u, v, huv⟩
      refine ⟨e u, e v, ?_⟩
      rw [hdeg (e u), hdeg (e v), e.symm_apply_apply u, e.symm_apply_apply v]
      exact huv
    have hsub' : Audit.A3770s25.paperIsSubregular G' := by
      rcases hsub_p with ⟨hgap, ⟨v, hv⟩⟩
      refine ⟨?_, ?_⟩
      · rw [paperMaxDegree_eq_maxDegree, paperMinDegree_eq_minDegree, hmax, hmin]
        rw [paperMaxDegree_eq_maxDegree, paperMinDegree_eq_minDegree] at hgap
        exact hgap
      · refine ⟨e v, fun u w hu hw => ?_⟩
        rw [hdeg u, hdeg w]
        exact hv (e.symm u) (e.symm w)
          (fun h => hu (e.symm.injective (h.trans (e.symm_apply_apply v).symm)))
          (fun h => hw (e.symm.injective (h.trans (e.symm_apply_apply v).symm)))
    obtain ⟨_, hmin_ge, hedge_gt⟩ := h (ULift V) G' hcard' hirr' hsub'
    refine ⟨?_, ?_⟩
    · rw [← hmin, ← paperMinDegree_eq_minDegree]
      exact hmin_ge
    · rw [← hedge]
      simpa [Fintype.card_ulift] using hedge_gt

end Sub.S3770s25
