import Mathlib
import Audit.A2878
import Audit.A2878s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2878s2

open Audit.A2878 SimpleGraph
open scoped Classical
universe u v
variable {V W : Type*}

private theorem mapCount (e : W ≃ V) (S : Set (Sym2 V)) :
    (Sym2.map e ⁻¹' S).ncard = S.ncard := by
  apply Set.ncard_preimage_of_injective_subset_range (Sym2.map.injective e.injective)
  intro z _
  refine ⟨Sym2.map e.symm z,?_⟩
  induction z using Sym2.inductionOn with
  | _ x y => simp [Sym2.map_mk]

private theorem cEq (e : W ≃ V) (G : SimpleGraph V) :
    ecount (G.comap e) = ecount G := by
  unfold ecount
  rw [edgeSet_comap]
  exact mapCount e _

private theorem dEq (e : W ≃ V) (G H : SimpleGraph V) :
    editCard (G.comap e) (H.comap e) = editCard G H := by
  unfold editCard
  rw [edgeSet_comap,edgeSet_comap]
  exact mapCount e ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet))

private theorem free (G : SimpleGraph V) (r : ℕ) :
    G.CliqueFree r ↔ ¬ ∃ f : Fin r → V, Function.Injective f ∧
      ∀ i j, i ≠ j → G.Adj (f i) (f j) := by
  rw [SimpleGraph.cliqueFree_iff]
  constructor
  · rintro h ⟨f,n,a⟩
    exact h.false ⟨⟨f,fun {i j} h => a i j h⟩,n⟩
  · intro h
    exact ⟨fun t => h ⟨t,t.injective,fun _ _ u => t.toHom.map_adj u⟩⟩

private theorem forward (e : W ≃ V) (G : SimpleGraph V) {p : ℕ} (a : G.CliqueFree p) :
    (G.comap e).CliqueFree p := by
  rw [free] at a ⊢
  rintro ⟨f,n,t⟩
  exact a ⟨e ∘ f,e.injective.comp n,fun i j h => t i j h⟩

private theorem backward (e : W ≃ V) (G : SimpleGraph V) {p t : ℕ}
    (a : ∃ c : W → Fin p, editCard (G.comap e) (multipartGraph c) ≤ t) :
    ∃ c : V → Fin p, editCard G (multipartGraph c) ≤ t := by
  obtain ⟨c,h⟩ := a
  have j : multipartGraph c = (multipartGraph (c ∘ e.symm)).comap e := by
    ext x y
    simp only [comap_adj,multipartGraph,Function.comp_apply,Equiv.symm_apply_apply]
  rw [j,dEq] at h
  exact ⟨_,h⟩

private theorem part {p n : ℕ} (c : Fin n → Fin p) :
    Audit.A2878s2.completeMultipartite c = multipartGraph c := by
  ext x y
  change (x ≠ y ∧ c x ≠ c y) ↔ c x ≠ c y
  exact ⟨And.right,fun h => ⟨fun a => h (congrArg c a),h⟩⟩

private theorem maximum (n p : ℕ) (hp : 1 ≤ p) :
    Audit.A2878s2.turanEdges n p = turanEdges n p := by
  unfold Audit.A2878s2.turanEdges
  apply le_antisymm
  · apply Finset.sup_le
    intro c _
    rw [part]
    have h := ecount_multipartGraph_le_turan c
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨s,hs,hs'⟩ := exists_partEdges_eq_turanEdges hp n
  let e := Fintype.equivOfCardEq (α := Fin n) (β := Σ i : Fin p, Fin (s i))
    (by rw [Fintype.card_fin,Fintype.card_sigma]; simp [hs])
  let c : Fin n → Fin p := fun i => (e i).1
  have sz : (fun i => (Finset.univ.filter (fun v => c v = i)).card) = s := by
    funext i
    rw [← Fintype.card_subtype]
    let u : Fin (s i) → {v : Fin n // c v = i} :=
      fun j => ⟨e.symm ⟨i,j⟩,by simp [c]⟩
    have ue (j : Fin (s i)) : e (u j).val = ⟨i,j⟩ := e.apply_symm_apply _
    have b : Function.Bijective u := by
      constructor
      · intro j k h
        have r := congrArg (fun x => e (Subtype.val x)) h
        change e (u j).val = e (u k).val at r
        rw [ue,ue] at r
        simpa using r
      · rintro ⟨v,h⟩
        change (e v).1 = i at h
        cases z : e v with
        | mk x j =>
          rw [z] at h
          change x = i at h
          subst x
          exact ⟨j, Subtype.ext (e.injective ((ue j).trans z.symm))⟩
    exact (Fintype.card_congr (Equiv.ofBijective u b)).symm.trans (Fintype.card_fin _)
  apply le_trans _ (Finset.le_sup (f := fun d => Audit.A2878s2.edgeCard
    (Audit.A2878s2.completeMultipartite d)) (Finset.mem_univ c))
  rw [part]
  change _ ≤ ecount (multipartGraph c)
  rw [ecount_multipartGraph,sz,hs']

theorem solution : Audit.A2878.claim_2.{u} ↔ Audit.A2878s2.claim_1 := by
  constructor
  · intro h n p t G _ hp a b
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have j := forward e G ((free G _).mpr a)
    rw [maximum n p hp] at b
    change (ecount G : ℤ) ≥ (turanEdges n p : ℤ) - (t : ℤ) at b
    have z : turanEdges (Fintype.card (ULift.{u} (Fin n))) p ≤ ecount (G.comap e) + t := by
      rw [Fintype.card_congr e,Fintype.card_fin,cEq]
      omega
    obtain ⟨c,r⟩ := backward e G (h _ _ t j z)
    exact ⟨c,by rw [part];exact r⟩
  · intro h X _ _ G _ p t a b
    cases isEmpty_or_nonempty X with
    | inl emp =>
      refine ⟨isEmptyElim,?_⟩
      have zero : ∀ A : SimpleGraph X, A.edgeSet = ∅ := by
        intro A
        ext z
        induction z using Sym2.inductionOn with
        | _ x y => exact isEmptyElim x
      simp [editCard,zero]
    | inr ne =>
      have hp : 1 ≤ p := by
        by_contra! z
        have e : p = 0 := by omega
        rw [e,zero_add,cliqueFree_one] at a
        exact a.false (Classical.choice ne)
      let e := (Fintype.equivFin X).symm
      have hn : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ne
      have r := (free _ _).mp (forward e G a)
      apply backward e G
      have z : (Audit.A2878s2.edgeCard (G.comap e) : ℤ) ≥
          (Audit.A2878s2.turanEdges (Fintype.card X) p : ℤ) - (t : ℤ) := by
        rw [maximum _ p hp]
        change (ecount (G.comap e) : ℤ) ≥ _
        rw [cEq]
        omega
      obtain ⟨c,q⟩ := h _ p t (G.comap e) hn hp r z
      rw [part] at q
      exact ⟨c,q⟩

end Sub.S2878s2
