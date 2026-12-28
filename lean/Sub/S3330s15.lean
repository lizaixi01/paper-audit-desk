import Mathlib
import Audit.A3330
import Audit.A3330s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s15

open Audit.A3330

universe u

private def pullVerts {n : ℕ} {V : Type u} [DecidableEq V]
    (f : Fin n ↪ V) (Z : Finset V) : Finset (Fin n) :=
  Finset.univ.filter (fun i => f i ∈ Z)

private theorem pull_mem {n : ℕ} {V : Type u} [DecidableEq V]
    (f : Fin n ↪ V) (Z : Finset V) (i : Fin n) :
    i ∈ pullVerts f Z ↔ f i ∈ Z := by
  simp [pullVerts]

private theorem free_iff {n : ℕ} (E : Finset (Finset (Fin n))) (Z : Finset (Fin n)) :
    indepSet E Z ↔ ∀ e ∈ E, ¬ e ⊆ Z := by
  unfold indepSet
  simp only [Finset.not_subset]

private theorem size_bound {V : Type u} [DecidableEq V] {H : Audit.A3330s15.Hypergraph V}
    {Z : Finset V} (h : Audit.A3330s15.IsIndependent H Z) :
    Z.card ≤ Audit.A3330s15.independenceNumber H := by
  classical
  unfold Audit.A3330s15.independenceNumber
  refine Finset.le_sup (b := Z) (f := fun T : Finset V => T.card) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h⟩

private theorem transfer_size {n d : ℕ} {V : Type u} [DecidableEq V]
    (f : Fin n ↪ V) (H : Audit.A3330s15.Hypergraph V) (E : Finset (Finset (Fin n)))
    (hf : ∀ i, f i ∈ H.vertices) (hc : H.vertices.card = n + d)
    (hb : d ≤ Audit.A3330s15.independenceNumber H)
    (he : ∀ Z : Finset V, Z ⊆ H.vertices → d < Z.card →
      (Audit.A3330s15.IsIndependent H Z ↔ indepSet E (pullVerts f Z))) :
    Audit.A3330s15.independenceNumber H = hyperAlpha n E + d := by
  classical
  let M := Finset.univ.map f
  let P := H.vertices \ M
  have hm (i : Fin n) : f i ∈ M :=
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hsub : M ⊆ H.vertices := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    exact hf i
  have hp : P.card = d := by
    dsimp only [P]
    rw [Finset.card_sdiff_of_subset hsub, hc]
    simp [M]
  have hnp (i : Fin n) : f i ∉ P :=
    fun hi => (Finset.mem_sdiff.mp hi).2 (hm i)
  apply Nat.le_antisymm
  · unfold Audit.A3330s15.independenceNumber
    apply Finset.sup_le
    intro Z hZ
    change Z.card ≤ hyperAlpha n E + d
    have hi : Audit.A3330s15.IsIndependent H Z := (Finset.mem_filter.mp hZ).2
    by_cases hz : d < Z.card
    · have hfree := (he Z hi.1 hz).mp hi
      have hle : (pullVerts f Z).card ≤ hyperAlpha n E := by
        unfold hyperAlpha
        refine Finset.le_sup (b := pullVerts f Z) (f := fun T : Finset (Fin n) => T.card) ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hfree⟩
      have hcover : Z ⊆ (pullVerts f Z).map f ∪ P := by
        intro v hv
        by_cases hvm : v ∈ M
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hvm
          exact Finset.mem_union.mpr (Or.inl
            (Finset.mem_map.mpr ⟨i, (pull_mem f Z i).mpr hv, rfl⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hi.1 hv, hvm⟩))
      have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      rw [Finset.card_map, hp] at hcard
      exact hcard.trans (Nat.add_le_add_right hle d)
    · omega
  · suffices h : hyperAlpha n E ≤ Audit.A3330s15.independenceNumber H - d by omega
    unfold hyperAlpha
    apply Finset.sup_le
    intro T hT
    change T.card ≤ Audit.A3330s15.independenceNumber H - d
    have hfree : indepSet E T := (Finset.mem_filter.mp hT).2
    have hdis : Disjoint (T.map f) P := by
      apply Finset.disjoint_left.mpr
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact hnp i
    have hcard : (T.map f ∪ P).card = T.card + d := by
      rw [Finset.card_union_of_disjoint hdis, Finset.card_map, hp]
    have hverts : T.map f ∪ P ⊆ H.vertices := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
        exact hf i
      · exact (Finset.mem_sdiff.mp hv).1
    have hpull : pullVerts f (T.map f ∪ P) = T := by
      ext i
      rw [pull_mem, Finset.mem_union, or_iff_left (hnp i)]
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
        rwa [← f.injective hji]
      · exact fun hi => Finset.mem_map.mpr ⟨i, hi, rfl⟩
    by_cases hz : d < (T.map f ∪ P).card
    · have hi := (he _ hverts hz).mpr (by rw [hpull]; exact hfree)
      have hu := size_bound hi
      omega
    · omega

private theorem relabel_size {n : ℕ} {V : Type u} [DecidableEq V]
    (f : Fin n ↪ V) (H : Audit.A3330s15.Hypergraph V)
    (hf : ∀ i, f i ∈ H.vertices)
    (hs : ∀ v ∈ H.vertices, ∃ i, f i = v)
    (hc : H.vertices.card = n) (he : ∀ e ∈ H.edges, e ⊆ H.vertices) :
    Audit.A3330s15.independenceNumber H = hyperAlpha n (H.edges.image (pullVerts f)) := by
  refine transfer_size (d := 0) f H (H.edges.image (pullVerts f)) hf hc (Nat.zero_le _) ?_
  intro Z hZ _
  rw [free_iff]
  constructor
  · intro hi a ha haZ
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp ha
    apply hi.2 e he'
    intro v hv
    obtain ⟨i, rfl⟩ := hs v (he e he' hv)
    exact (pull_mem f Z i).mp (haZ ((pull_mem f e i).mpr hv))
  · intro hi
    refine ⟨hZ, ?_⟩
    intro e he' heZ
    apply hi (pullVerts f e) (Finset.mem_image.mpr ⟨e, he', rfl⟩)
    intro i hi'
    exact (pull_mem f Z i).mpr (heZ ((pull_mem f e i).mp hi'))

private noncomputable def enlarge {n : ℕ} {V : Type u} [DecidableEq V]
    (s : Finset V) (f : Fin n ↪ V) (E : Finset (Finset (Fin n))) :
    Audit.A3330s15.Hypergraph V := by
  classical
  exact ⟨s, (s.powersetCard (n + 2 + 1)).filter (fun U => ∃ e ∈ E, e.map f ⊆ U)⟩

private theorem enlarge_mem {n : ℕ} {V : Type u} [DecidableEq V]
    (s : Finset V) (f : Fin n ↪ V) (E : Finset (Finset (Fin n))) (U : Finset V) :
    U ∈ (enlarge s f E).edges ↔
      (U ⊆ s ∧ U.card = n + 2 + 1) ∧ ∃ e ∈ E, e.map f ⊆ U := by
  classical
  simp only [enlarge, Finset.mem_filter, Finset.mem_powersetCard]

private theorem enlarge_size {n : ℕ} {V : Type u} [DecidableEq V]
    (s : Finset V) (f : Fin n ↪ V) (E : Finset (Finset (Fin n)))
    (hf : ∀ i, f i ∈ s) (hc : s.card = n + (n + 2)) :
    Audit.A3330s15.independenceNumber (enlarge s f E) = hyperAlpha n E + (n + 2) := by
  refine transfer_size f (enlarge s f E) E hf hc ?_ ?_
  · obtain ⟨Z, _, hz, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset s)
      (show (∅ : Finset V).card ≤ n + 2 by simp) (show n + 2 ≤ s.card by omega)
    rw [← hcard]
    apply size_bound
    refine ⟨hz, ?_⟩
    intro U hU hUZ
    have hu := ((enlarge_mem s f E U).mp hU).1.2
    have hle := Finset.card_le_card hUZ
    omega
  · intro Z hz hZ
    change Z ⊆ s at hz
    rw [free_iff]
    constructor
    · intro hi e he heZ
      have hmap : e.map f ⊆ Z := by
        intro v hv
        obtain ⟨i, hi', rfl⟩ := Finset.mem_map.mp hv
        exact (pull_mem f Z i).mp (heZ hi')
      have hec : (e.map f).card ≤ n + 2 + 1 := by
        rw [Finset.card_map]
        have hle : e.card ≤ n := by simpa using Finset.card_le_univ e
        omega
      obtain ⟨U, hem, hUZ, hu⟩ := Finset.exists_subsuperset_card_eq hmap hec hZ
      exact hi.2 U ((enlarge_mem s f E U).mpr
        ⟨⟨by intro w hw; exact hz (hUZ hw), hu⟩, e, he, hem⟩) hUZ
    · intro hi
      refine ⟨hz, ?_⟩
      intro U hU hUZ
      obtain ⟨_, e, he, hm⟩ := (enlarge_mem s f E U).mp hU
      apply hi e he
      intro i hi'
      exact (pull_mem f Z i).mpr (hUZ (hm (Finset.mem_map.mpr ⟨i, hi', rfl⟩)))

theorem solution : Audit.A3330.claim_15 ↔ Audit.A3330s15.claim_1.{u} := by
  constructor
  · intro h V inst r n H H' _ _ hH hverts hH' hsub
    let f : Fin H.vertices.card ↪ V :=
      ⟨fun i => (H.vertices.equivFin.symm i).val, by
        intro i j hij
        exact H.vertices.equivFin.symm.injective (Subtype.ext hij)⟩
    have hf : ∀ i, f i ∈ H.vertices := fun i => (H.vertices.equivFin.symm i).property
    have hs : ∀ v ∈ H.vertices, ∃ i, f i = v := by
      intro v hv
      refine ⟨H.vertices.equivFin ⟨v, hv⟩, ?_⟩
      exact congrArg Subtype.val (H.vertices.equivFin.symm_apply_apply ⟨v, hv⟩)
    have ha := relabel_size f H hf hs rfl (fun e he => (hH e he).1)
    have hb := relabel_size f H' (by rw [hverts]; exact hf) (by rw [hverts]; exact hs)
      (congrArg Finset.card hverts) (fun e he => (hH' e he).1)
    rw [ha, hb]
    apply h
    intro a ha'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha'
    exact Finset.mem_image.mpr ⟨e, hsub he, rfl⟩
  · intro h n E F hsub
    let V := ULift.{u} (Fin n ⊕ Fin (n + 2))
    let s : Finset V := Finset.univ
    let f : Fin n ↪ V :=
      ⟨fun i => ULift.up (Sum.inl i), by
        intro i j hij
        exact Sum.inl.inj (congrArg ULift.down hij)⟩
    have hf : ∀ i, f i ∈ s := fun _ => Finset.mem_univ _
    have hc : s.card = n + (n + 2) := by simp [s, V, Fintype.card_sum]
    have hreg (G : Finset (Finset (Fin n))) : Audit.A3330s15.IsRGraph (n + 2 + 1) (enlarge s f G) :=
      fun U hU => ((enlarge_mem s f G U).mp hU).1
    have hmon : (enlarge s f F).edges ⊆ (enlarge s f E).edges := by
      intro U hU
      obtain ⟨hu, e, he, hm⟩ := (enlarge_mem s f F U).mp hU
      exact (enlarge_mem s f E U).mpr ⟨hu, e, hsub he, hm⟩
    have hcmp := h (n + 2) s.card (enlarge s f E) (enlarge s f F)
      (by omega) rfl (hreg E) rfl (hreg F) hmon
    rw [enlarge_size s f E hf hc, enlarge_size s f F hf hc] at hcmp
    exact Nat.le_of_add_le_add_right hcmp

end Sub.S3330s15
