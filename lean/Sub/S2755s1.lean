import Mathlib
import Audit.A2755
import Audit.A2755s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2755s1

theorem solution : Audit.A2755.claim_1 ↔ Audit.A2755s1.claim_1 := by
  unfold Audit.A2755.claim_1 Audit.A2755s1.claim_1
  constructor
  · intro h V _ _ G k hk P Q hQP hP
    let n := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let E : Fin n → Fin n → Prop := fun a b => G.Adj (e.symm a) (e.symm b)
    have hEsym : ∀ a b, E a b → E b a := fun a b hab => G.symm.symm _ _ hab
    have hEirrefl : ∀ a, ¬ E a a := fun a ha => G.loopless.irrefl (e.symm a) ha
    let P' : Finset (Fin n) := P.map e.toEmbedding
    let Q' : Finset (Fin n) := Q.map e.toEmbedding
    have hQP' : Q' ⊆ P' := Finset.map_subset_map.mpr hQP
    have hP' : Audit.A2755.IsKPlex E k P' := by
      intro v' hv'
      rcases Finset.mem_map.mp hv' with ⟨v, hv, rfl⟩
      have hvP := hP v hv
      have hcard : (Audit.A2755.PlexMissing E P' (e.toEmbedding v)).card =
          ({u | u ∈ P ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard + 1 := by
        have hmem : e.toEmbedding v ∈ Audit.A2755.PlexMissing E P' (e.toEmbedding v) := by
          simp only [Audit.A2755.PlexMissing, Audit.A2755.PlexNonNeighboursIn, Finset.mem_filter]
          exact ⟨hv', fun h' => hEirrefl (e.toEmbedding v) h'⟩
        rw [← Finset.card_erase_add_one hmem]
        congr 1
        have hset : (↑((Audit.A2755.PlexMissing E P' (e.toEmbedding v)).erase (e.toEmbedding v)) : Set (Fin n)) =
            e '' {u | u ∈ P ∧ u ≠ v ∧ ¬ G.Adj v u} := by
          ext x
          simp only [P', Finset.mem_coe, Finset.mem_erase, Audit.A2755.PlexMissing,
            Audit.A2755.PlexNonNeighboursIn, Finset.mem_filter, Finset.mem_map,
            Equiv.coe_toEmbedding, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hxne, ⟨u, hu, rfl⟩, hE⟩
            refine ⟨u, ⟨hu, fun huv => hxne (congrArg e huv), ?_⟩, rfl⟩
            intro hadj
            apply hE
            simpa [E] using hadj
          · rintro ⟨u, ⟨hu, hne, hnadj⟩, rfl⟩
            refine ⟨fun heq => hne (e.injective heq), ⟨u, hu, rfl⟩, ?_⟩
            simpa [E] using hnadj
        rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ e.injective]
      omega
    have hQ' := h E k Q' P' hEsym hEirrefl hk hQP' hP'
    intro v hv
    have hv' : e.toEmbedding v ∈ Q' := Finset.mem_map.mpr ⟨v, hv, rfl⟩
    have hvQ' := hQ' (e.toEmbedding v) hv'
    have hcard : (Audit.A2755.PlexMissing E Q' (e.toEmbedding v)).card =
        ({u | u ∈ Q ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard + 1 := by
      have hmem : e.toEmbedding v ∈ Audit.A2755.PlexMissing E Q' (e.toEmbedding v) := by
        simp only [Audit.A2755.PlexMissing, Audit.A2755.PlexNonNeighboursIn, Finset.mem_filter]
        exact ⟨hv', fun h' => hEirrefl (e.toEmbedding v) h'⟩
      rw [← Finset.card_erase_add_one hmem]
      congr 1
      have hset : (↑((Audit.A2755.PlexMissing E Q' (e.toEmbedding v)).erase (e.toEmbedding v)) : Set (Fin n)) =
          e '' {u | u ∈ Q ∧ u ≠ v ∧ ¬ G.Adj v u} := by
        ext x
        simp only [Q', Finset.mem_coe, Finset.mem_erase, Audit.A2755.PlexMissing,
          Audit.A2755.PlexNonNeighboursIn, Finset.mem_filter, Finset.mem_map,
          Equiv.coe_toEmbedding, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxne, ⟨u, hu, rfl⟩, hE⟩
          refine ⟨u, ⟨hu, fun huv => hxne (congrArg e huv), ?_⟩, rfl⟩
          intro hadj
          apply hE
          simpa [E] using hadj
        · rintro ⟨u, ⟨hu, hne, hnadj⟩, rfl⟩
          refine ⟨fun heq => hne (e.injective heq), ⟨u, hu, rfl⟩, ?_⟩
          simpa [E] using hnadj
      rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ e.injective]
    omega
  · intro h α _ E k P Q hEsym hEirrefl hk hPQ hQ
    let V := ULift {x : α // x ∈ Q}
    let G : SimpleGraph V :=
      { Adj := fun x y => E x.down.1 y.down.1
        symm := ⟨fun _ _ hxy => hEsym _ _ hxy⟩
        loopless := ⟨fun x hx => hEirrefl x.down.1 hx⟩ }
    let Q' : Finset V := Finset.univ
    let P' : Finset V := Finset.univ.filter (fun x => x.down.1 ∈ P)
    have hPQ' : P' ⊆ Q' := Finset.filter_subset _ _
    let f : V → α := fun x => x.down.1
    have hf : Function.Injective f := fun x y hxy => ULift.ext (Subtype.ext hxy)
    have hQ' : Audit.A2755s1.IsKPlex G Q' k := by
      intro v _
      have hvQ := hQ v.down.1 v.down.2
      have hcard : ({u | u ∈ Q' ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard + 1 =
          (Audit.A2755.PlexMissing E Q v.down.1).card := by
        have hmem : v.down.1 ∈ Audit.A2755.PlexMissing E Q v.down.1 := by
          simp only [Audit.A2755.PlexMissing, Audit.A2755.PlexNonNeighboursIn, Finset.mem_filter]
          exact ⟨v.down.2, hEirrefl v.down.1⟩
        rw [← Finset.card_erase_add_one hmem]
        congr 1
        have hset : f '' ({u | u ∈ Q' ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V) =
            (↑((Audit.A2755.PlexMissing E Q v.down.1).erase v.down.1) : Set α) := by
          ext y
          simp only [Set.mem_image, Set.mem_ofPred_eq, Q', Finset.mem_univ, true_and,
            Finset.mem_coe, Finset.mem_erase, Audit.A2755.PlexMissing,
            Audit.A2755.PlexNonNeighboursIn, Finset.mem_filter, G, f]
          constructor
          · rintro ⟨x, ⟨hne, hnadj⟩, rfl⟩
            exact ⟨fun hxy => hne (hf hxy), x.down.2, hnadj⟩
          · rintro ⟨hne, hyQ, hnadj⟩
            exact ⟨ULift.up ⟨y, hyQ⟩, ⟨fun hxy => hne (congrArg f hxy), hnadj⟩, rfl⟩
        rw [← Set.ncard_image_of_injective _ hf, hset, Set.ncard_coe_finset]
      omega
    have hP' := h G k hk Q' P' hPQ' hQ'
    intro v hv
    have hvQ : v ∈ Q := hPQ hv
    let v' : V := ULift.up ⟨v, hvQ⟩
    have hv' : v' ∈ P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hvP' := hP' v' hv'
    have hcard : ({u | u ∈ P' ∧ u ≠ v' ∧ ¬ G.Adj v' u} : Set V).ncard + 1 =
        (Audit.A2755.PlexMissing E P v).card := by
      have hmem : v ∈ Audit.A2755.PlexMissing E P v := by
        simp only [Audit.A2755.PlexMissing, Audit.A2755.PlexNonNeighboursIn, Finset.mem_filter]
        exact ⟨hv, hEirrefl v⟩
      rw [← Finset.card_erase_add_one hmem]
      congr 1
      have hset : f '' ({u | u ∈ P' ∧ u ≠ v' ∧ ¬ G.Adj v' u} : Set V) =
          (↑((Audit.A2755.PlexMissing E P v).erase v) : Set α) := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, P', Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_coe, Finset.mem_erase, Audit.A2755.PlexMissing,
          Audit.A2755.PlexNonNeighboursIn, G, f, v']
        constructor
        · rintro ⟨x, ⟨hxP, hne, hnadj⟩, rfl⟩
          exact ⟨fun hxy => hne (hf hxy), hxP, hnadj⟩
        · rintro ⟨hne, hyP, hnadj⟩
          exact ⟨ULift.up ⟨y, hPQ hyP⟩, ⟨hyP, fun hxy => hne (congrArg f hxy), hnadj⟩, rfl⟩
      rw [← Set.ncard_image_of_injective _ hf, hset, Set.ncard_coe_finset]
    omega

end Sub.S2755s1
