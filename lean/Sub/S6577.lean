import Audit.A4337
import Audit.A4337s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6577

open scoped Classical

private lemma walk_iff_reachable {V : Type} (G : SimpleGraph V) (u v : V) :
    Audit.A4337.Walk G.Adj u v ↔ G.Reachable u v := by
  constructor
  · intro w
    induction w with
    | refl => exact SimpleGraph.Reachable.refl u
    | @step a b _ hab ih => exact ih.trans (SimpleGraph.Adj.reachable hab)
  · rintro ⟨p⟩
    induction p with
    | nil => exact Audit.A4337.Walk.refl
    | @cons a b c hab _ ih =>
      have h1 : Audit.A4337.Walk G.Adj a b := Audit.A4337.Walk.step Audit.A4337.Walk.refl hab
      have htrans : ∀ {x y z : V}, Audit.A4337.Walk G.Adj x y →
          Audit.A4337.Walk G.Adj y z → Audit.A4337.Walk G.Adj x z := by
        intro x y z p1 p2
        induction p2 with
        | refl => exact p1
        | step _ h ih2 => exact Audit.A4337.Walk.step ih2 h
      exact htrans h1 ih

private lemma simpleConnected_iff {V : Type} (G : SimpleGraph V) :
    Audit.A4337.SimpleConnected G.Adj ↔ G.Connected := by
  constructor
  · rintro ⟨_, _, hne, hwalk⟩
    exact ⟨fun u v => (walk_iff_reachable G u v).mp (hwalk u v)⟩
  · intro hconn
    refine ⟨fun v h => G.ne_of_adj h rfl, fun _ _ h => h.symm, hconn.nonempty, fun u v => ?_⟩
    exact (walk_iff_reachable G u v).mpr (hconn u v)

private lemma dominates_iff {V : Type} (G : SimpleGraph V) (S : Finset V) (L : List V)
    (hmem : ∀ x, x ∈ L ↔ x ∈ S) :
    Audit.A4337.Dominates G.Adj L ↔ Audit.A4337s1.IsDominatingSet G S := by
  unfold Audit.A4337.Dominates Audit.A4337s1.IsDominatingSet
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
      Audit.A4337s1.IsTotalDominatingSet (Audit.A4337s1.prism G) S := by
  unfold Audit.A4337.TotalDominates Audit.A4337s1.IsTotalDominatingSet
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
    Audit.A4337.MinimumSize (Audit.A4337.Dominates G.Adj) (Audit.A4337s1.domNum G) := by
  have hne : { k : ℕ | ∃ S : Finset V, Audit.A4337s1.IsDominatingSet G S ∧ S.card = k }.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, fun v => Or.inl (Finset.mem_univ v), rfl⟩
  constructor
  · obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
    refine ⟨S.toList, S.nodup_toList, ?_, ?_⟩
    · exact (dominates_iff G S S.toList (fun x => Finset.mem_toList)).mpr hS
    · rw [Finset.length_toList]
      exact hcard
  · intro E hnd hE
    have hS : Audit.A4337s1.IsDominatingSet G E.toFinset :=
      (dominates_iff G E.toFinset E (fun x => List.mem_toFinset.symm)).mp hE
    have hle : Audit.A4337s1.domNum G ≤ E.toFinset.card :=
      Nat.sInf_le ⟨E.toFinset, hS, rfl⟩
    rwa [List.toFinset_card_of_nodup hnd] at hle

private lemma totalDomNum_minimumSize {V : Type} [Fintype V] (G : SimpleGraph V) :
    Audit.A4337.MinimumSize (Audit.A4337.TotalDominates (Audit.A4337.Prism G.Adj))
      (Audit.A4337s1.totalDomNum (Audit.A4337s1.prism G)) := by
  have hne : { k : ℕ | ∃ S : Finset (V × Bool),
      Audit.A4337s1.IsTotalDominatingSet (Audit.A4337s1.prism G) S ∧ S.card = k }.Nonempty := by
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
    have hS : Audit.A4337s1.IsTotalDominatingSet (Audit.A4337s1.prism G) E.toFinset :=
      (totalDominates_prism_iff G E.toFinset E (fun x => List.mem_toFinset.symm)).mp hE
    have hle : Audit.A4337s1.totalDomNum (Audit.A4337s1.prism G) ≤ E.toFinset.card :=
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
    Audit.A4337s1.domNum G₁ = Audit.A4337s1.domNum G₂ := by
  unfold Audit.A4337s1.domNum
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
    Audit.A4337s1.totalDomNum (Audit.A4337s1.prism G₁) =
      Audit.A4337s1.totalDomNum (Audit.A4337s1.prism G₂) := by
  let ep : Audit.A4337s1.prism G₁ ≃g Audit.A4337s1.prism G₂ :=
    { toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl Bool)
      map_rel_iff' := by
        rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
        simp [Audit.A4337s1.prism, e.map_rel_iff] }
  unfold Audit.A4337s1.totalDomNum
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

theorem solution : Audit.A4337.claim_1 ↔ Audit.A4337s1.claim_1 := by
  constructor
  · intro h k hk
    obtain ⟨n, R, g, t, hconn, hg, ht, heq⟩ := h k hk
    let G : SimpleGraph (Fin n) :=
      { Adj := R
        symm := ⟨hconn.2.1⟩
        loopless := ⟨hconn.1⟩ }
    have hGconn : G.Connected := (simpleConnected_iff G).mp hconn
    have hg_eq : g = Audit.A4337s1.domNum G := minimumSize_unique hg (domNum_minimumSize G)
    have ht_eq : t = Audit.A4337s1.totalDomNum (Audit.A4337s1.prism G) :=
      minimumSize_unique ht (totalDomNum_minimumSize G)
    refine ⟨Fin n, inferInstance, G, hGconn, ?_⟩
    rw [← hg_eq, ← ht_eq]
    exact heq
  · intro h k hk
    obtain ⟨V, instF, G, hconn, heq⟩ := h k hk
    letI : Fintype V := instF
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
    let hIso : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [G'] }
    have hconn' : G'.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn ⊢
      obtain ⟨v₀, hv₀⟩ := hconn
      refine ⟨e v₀, fun w => ?_⟩
      simpa [hIso] using (hv₀ (e.symm w)).map hIso.toHom
    refine ⟨n, G'.Adj, Audit.A4337s1.domNum G',
      Audit.A4337s1.totalDomNum (Audit.A4337s1.prism G'),
      (simpleConnected_iff G').mpr hconn', domNum_minimumSize G', totalDomNum_minimumSize G', ?_⟩
    rw [← domNum_iso hIso, ← totalDomNum_prism_iso hIso]
    exact heq

end Sub.S6577
