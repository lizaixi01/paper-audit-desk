import Audit.A4337
import Audit.A4337s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6575

open scoped Classical

private lemma dominates_iff {V : Type} (G : SimpleGraph V) (S : Finset V) (L : List V)
    (hmem : ∀ x, x ∈ L ↔ x ∈ S) :
    Audit.A4337.Dominates G.Adj L ↔ Audit.A4337s22.IsDominatingSet G S := by
  unfold Audit.A4337.Dominates Audit.A4337s22.IsDominatingSet
  refine forall_congr' fun v => ?_
  simp only [hmem]
  constructor
  · rintro (hv | ⟨u, hu, huv⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨u, hu, huv.symm⟩
  · rintro (hv | ⟨u, hu, huv⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨u, hu, huv.symm⟩

private lemma totalDominates_prism_iff {V : Type} (G : SimpleGraph V)
    (S : Finset (V × Bool)) (L : List (V × Bool)) (hmem : ∀ x, x ∈ L ↔ x ∈ S) :
    Audit.A4337.TotalDominates (Audit.A4337.Prism G.Adj) L ↔
      Audit.A4337s22.IsTotalDominatingSet (Audit.A4337s22.prism G) S := by
  unfold Audit.A4337.TotalDominates Audit.A4337s22.IsTotalDominatingSet
  refine forall_congr' fun v => ?_
  constructor
  · rintro ⟨u, hu, huv⟩
    refine ⟨u, (hmem u).mp hu, ?_⟩
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩
  · rintro ⟨u, hu, huv⟩
    refine ⟨u, (hmem u).mpr hu, ?_⟩
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩

private lemma domNum_minimumSize {V : Type} [Fintype V] (G : SimpleGraph V) :
    Audit.A4337.MinimumSize (Audit.A4337.Dominates G.Adj) (Audit.A4337s22.domNum G) := by
  have hne : { k : ℕ | ∃ S : Finset V, Audit.A4337s22.IsDominatingSet G S ∧ S.card = k }.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, fun v => Or.inl (Finset.mem_univ v), rfl⟩
  constructor
  · obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
    refine ⟨S.toList, S.nodup_toList, ?_, ?_⟩
    · exact (dominates_iff G S S.toList (fun x => Finset.mem_toList)).mpr hS
    · rw [Finset.length_toList]
      exact hcard
  · intro E hnd hE
    have hS : Audit.A4337s22.IsDominatingSet G E.toFinset :=
      (dominates_iff G E.toFinset E (fun x => List.mem_toFinset.symm)).mp hE
    have hle : Audit.A4337s22.domNum G ≤ E.toFinset.card :=
      Nat.sInf_le ⟨E.toFinset, hS, rfl⟩
    rwa [List.toFinset_card_of_nodup hnd] at hle

private lemma totalDomNum_minimumSize {V : Type} [Fintype V] (G : SimpleGraph V) :
    Audit.A4337.MinimumSize (Audit.A4337.TotalDominates (Audit.A4337.Prism G.Adj))
      (Audit.A4337s22.totalDomNum (Audit.A4337s22.prism G)) := by
  have hne : { k : ℕ | ∃ S : Finset (V × Bool),
      Audit.A4337s22.IsTotalDominatingSet (Audit.A4337s22.prism G) S ∧ S.card = k }.Nonempty := by
    refine ⟨(Finset.univ : Finset (V × Bool)).card, Finset.univ, fun ⟨u, b⟩ => ?_, rfl⟩
    refine ⟨(u, !b), Finset.mem_univ _, Or.inl ⟨rfl, ?_⟩⟩
    cases b <;> simp
  constructor
  · obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
    refine ⟨S.toList, S.nodup_toList, ?_, ?_⟩
    · exact (totalDominates_prism_iff G S S.toList (fun x => Finset.mem_toList)).mpr hS
    · rw [Finset.length_toList]
      exact hcard
  · intro E hnd hE
    have hS : Audit.A4337s22.IsTotalDominatingSet (Audit.A4337s22.prism G) E.toFinset :=
      (totalDominates_prism_iff G E.toFinset E (fun x => List.mem_toFinset.symm)).mp hE
    have hle : Audit.A4337s22.totalDomNum (Audit.A4337s22.prism G) ≤ E.toFinset.card :=
      Nat.sInf_le ⟨E.toFinset, hS, rfl⟩
    rwa [List.toFinset_card_of_nodup hnd] at hle

private lemma minimumSize_unique {V : Type} {P : List V → Prop} {m₁ m₂ : ℕ}
    (h1 : Audit.A4337.MinimumSize P m₁) (h2 : Audit.A4337.MinimumSize P m₂) : m₁ = m₂ := by
  apply le_antisymm
  · obtain ⟨D, hnd, hD, hlen⟩ := h2.1
    rw [← hlen]
    exact h1.2 D hnd hD
  · obtain ⟨D, hnd, hD, hlen⟩ := h1.1
    rw [← hlen]
    exact h2.2 D hnd hD

private lemma domNum_iso {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) :
    Audit.A4337s22.domNum G₁ = Audit.A4337s22.domNum G₂ := by
  unfold Audit.A4337s22.domNum
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.toEquiv.toEmbedding, fun v => ?_, Finset.card_map _⟩
    rcases hS (e.symm v) with hv | ⟨u, hu, huv⟩
    · exact Or.inl (Finset.mem_map.mpr ⟨e.symm v, hv, e.apply_symm_apply v⟩)
    · refine Or.inr ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
      simpa using e.map_rel_iff.mpr huv
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.symm.toEquiv.toEmbedding, fun v => ?_, Finset.card_map _⟩
    rcases hS (e v) with hv | ⟨u, hu, huv⟩
    · exact Or.inl (Finset.mem_map.mpr ⟨e v, hv, e.symm_apply_apply v⟩)
    · refine Or.inr ⟨e.symm u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
      simpa using e.symm.map_rel_iff.mpr huv

private lemma totalDomNum_prism_iso {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) :
    Audit.A4337s22.totalDomNum (Audit.A4337s22.prism G₁) =
      Audit.A4337s22.totalDomNum (Audit.A4337s22.prism G₂) := by
  let ep : Audit.A4337s22.prism G₁ ≃g Audit.A4337s22.prism G₂ :=
    { toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl Bool)
      map_rel_iff' := by
        rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
        simp [Audit.A4337s22.prism, e.map_rel_iff] }
  unfold Audit.A4337s22.totalDomNum
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map ep.toEquiv.toEmbedding, fun v => ?_, Finset.card_map _⟩
    obtain ⟨u, hu, huv⟩ := hS (ep.symm v)
    refine ⟨ep u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
    simpa using ep.map_rel_iff.mpr huv
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map ep.symm.toEquiv.toEmbedding, fun v => ?_, Finset.card_map _⟩
    obtain ⟨u, hu, huv⟩ := hS (ep v)
    refine ⟨ep.symm u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
    simpa using ep.symm.map_rel_iff.mpr huv

theorem solution : Audit.A4337.claim_22 ↔ Audit.A4337s22.claim_1 := by
  constructor
  · intro h V instF G
    letI : Fintype V := instF
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
    let hIso : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [G'] }
    have hsimp : Audit.A4337.IsSimple G'.Adj :=
      ⟨fun v h => G'.ne_of_adj h rfl, fun _ _ h => h.symm⟩
    have hnat := h n G'.Adj (Audit.A4337s22.domNum G')
      (Audit.A4337s22.totalDomNum (Audit.A4337s22.prism G'))
      hsimp (domNum_minimumSize G') (totalDomNum_minimumSize G')
    rw [← domNum_iso hIso, ← totalDomNum_prism_iso hIso] at hnat
    have hreal : (3 : ℝ) * (Audit.A4337s22.domNum G : ℝ) ≤
        2 * (Audit.A4337s22.totalDomNum (Audit.A4337s22.prism G) : ℝ) := by
      exact_mod_cast hnat
    linarith
  · intro h n R g t hsimp hg ht
    let G : SimpleGraph (Fin n) :=
      { Adj := R
        symm := ⟨hsimp.2⟩
        loopless := ⟨hsimp.1⟩ }
    have hg_eq : g = Audit.A4337s22.domNum G := minimumSize_unique hg (domNum_minimumSize G)
    have ht_eq : t = Audit.A4337s22.totalDomNum (Audit.A4337s22.prism G) :=
      minimumSize_unique ht (totalDomNum_minimumSize G)
    have hreal := h (Fin n) G
    rw [← hg_eq, ← ht_eq] at hreal
    have h2 : (3 : ℝ) * (g : ℝ) ≤ 2 * (t : ℝ) := by linarith
    exact_mod_cast h2

end Sub.S6575
