import Mathlib
import Audit.A4259
import Audit.A4259s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4259s1

-- Revalidation of the structural proof in Sub.S7624 originally submitted by Cicardo4657.
open Finset
open Audit.A4259.GowersHypergraphReadback
open Audit.A4259s1

theorem density_cast {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) :
    edgeFraction G A B = (G.edgeDensity A B : ℝ) := by
  classical
  rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul]
  simp only [Rat.cast_natCast]
  unfold edgeFraction
  congr 3
  ext p
  simp [SimpleGraph.mem_interedges_iff, and_assoc]

theorem from_regular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} {A B : Finset (Fin n)} (h : printRegular G ε A B) :
    regularPair G ε A B := by
  intro S T hs ht hS hT
  rw [density_cast, density_cast]
  exact h S hs T ht hS hT

theorem relabel_density {V : Type} [DecidableEq V] {n : ℕ} (e : Fin n ≃ V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset (Fin n)) :
    edgeFraction (G.comap e) S T =
    (G.edgeDensity (S.map e.toEmbedding) (T.map e.toEmbedding) : ℝ) := by
  classical
  have h : G.interedges (S.map e.toEmbedding) (T.map e.toEmbedding) =
      ((G.comap e).interedges S T).map (e.prodCongr e).toEmbedding := by
    ext ⟨x,y⟩
    simp [SimpleGraph.mem_interedges_iff, mem_map_equiv]
  rw [density_cast, SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def,
    h, card_map, card_map, card_map]

theorem to_regular {V : Type} [DecidableEq V] {n : ℕ} (e : Fin n ≃ V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} {A B : Finset (Fin n)}
    (h : regularPair (G.comap e) ε A B) :
    printRegular G ε (A.map e.toEmbedding) (B.map e.toEmbedding) := by
  intro S hs T ht hS hT
  have back (U : Finset V) :
      (U.map e.symm.toEmbedding).map e.toEmbedding = U := by
    ext x
    simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  have pre (U : Finset V) (W : Finset (Fin n)) (hw : U ⊆ W.map e.toEmbedding) :
      U.map e.symm.toEmbedding ⊆ W := by
    apply (map_subset_map (f := e.toEmbedding)).mp
    rwa [back]
  have hh := h _ _ (pre S A hs) (pre T B ht)
    (by simpa only [card_map] using hS) (by simpa only [card_map] using hT)
  rw [relabel_density, relabel_density, back, back] at hh
  exact hh

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4259.claim_1 ↔ Audit.A4259s1.claim_1 := by
  classical
  constructor
  · intro h ε hε
    obtain ⟨L, hL, hall⟩ := h ε hε
    refine ⟨L, hL, ?_⟩
    intro n G
    obtain ⟨P, hP, heq, hbad⟩ := hall (Fin n) G
    let e := P.parts.equivFin.symm
    let W : Fin P.parts.card → Finset (Fin n) := fun i => (e i).val
    have mem (i) : W i ∈ P.parts := (e i).property
    have inj : Function.Injective W := fun _ _ h => e.injective (Subtype.ext h)
    let bad := (univ : Finset (Fin P.parts.card × Fin P.parts.card)).filter
      (fun p => ¬ printRegular G ε (W p.1) (W p.2))
    refine ⟨P.parts.card, W, bad, hP, fun i => P.nonempty_of_mem_parts (mem i), ?_,
      fun i j => heq (mem i) (mem j), ?_, ?_⟩
    · intro v
      obtain ⟨U, hu, hv⟩ := P.exists_mem (mem_univ v)
      let i := e.symm ⟨U, hu⟩
      have hi : W i = U := by simp [W, i]
      have hvi : v ∈ W i := by rwa [hi]
      refine ⟨i, hvi, ?_⟩
      intro j hj
      apply inj
      rw [hi]
      exact P.eq_of_mem_parts (mem j) hu hj hv
    · have size : bad.card ≤ (allNonregular G ε P.parts).card := by
        apply card_le_card_of_injOn (fun p => (W p.1, W p.2))
        · intro p hp
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem p.1, mem p.2⟩, (mem_filter.mp hp).2⟩
        · intro x _ y _ hxy
          exact Prod.ext (inj (congrArg Prod.fst hxy)) (inj (congrArg Prod.snd hxy))
      exact (Nat.cast_le.mpr size).trans hbad
    · intro i j hij
      apply from_regular
      by_contra hn
      exact hij (mem_filter.mpr ⟨mem_univ _, hn⟩)
  · intro h ε hε
    obtain ⟨L, hL, hall⟩ := h ε hε
    refine ⟨L, hL, ?_⟩
    intro V instV decV G decG
    let e := (Fintype.equivFin V).symm
    obtain ⟨K, W, bad, hK, hne, huniq, heq, hcard, hreg⟩ :=
      hall (Fintype.card V) (G.comap e)
    let U := fun i => (W i).map e.toEmbedding
    let parts := univ.image U
    have mem (i : Fin K) : U i ∈ parts := mem_image.mpr ⟨i, mem_univ i, rfl⟩
    have pull (x : V) (i : Fin K) : x ∈ U i ↔ e.symm x ∈ W i := mem_map_equiv
    have inj : Function.Injective U := by
      intro i j hij
      have hwij := map_injective e.toEmbedding hij
      obtain ⟨v, hv⟩ := hne i
      exact (huniq v).unique hv (hwij ▸ hv)
    have cover (x : V) (_ : x ∈ (univ : Finset V)) : ∃! t ∈ parts, x ∈ t := by
      obtain ⟨i, hi, hu⟩ := huniq (e.symm x)
      refine ⟨U i, ⟨mem i, (pull x i).mpr hi⟩, ?_⟩
      rintro t ⟨ht, hx⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp ht
      exact congrArg U (hu j ((pull x j).mp hx))
    have noEmpty : ∅ ∉ parts := by
      intro hem
      obtain ⟨i, _, hi⟩ := mem_image.mp hem
      exact (hne i).ne_empty (map_eq_empty.mp hi)
    let P := Finpartition.ofExistsUnique parts (fun _ _ => subset_univ _) cover noEmpty
    have hparts : P.parts = parts := rfl
    have count : P.parts.card = K := by
      rw [hparts, show parts = univ.image U from rfl, card_image_of_injective _ inj,
        card_univ, Fintype.card_fin]
    refine ⟨P, count.le.trans hK, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp (show a ∈ parts from ha)
      obtain ⟨j, _, rfl⟩ := mem_image.mp (show b ∈ parts from hb)
      simpa only [U, card_map] using heq i j
    · have sub : allNonregular G ε P.parts ⊆ bad.image (fun p => (U p.1, U p.2)) := by
        rintro ⟨a,b⟩ hpair
        obtain ⟨hab, hn⟩ := mem_filter.mp hpair
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        obtain ⟨i, _, rfl⟩ := mem_image.mp (show a ∈ parts from ha)
        obtain ⟨j, _, rfl⟩ := mem_image.mp (show b ∈ parts from hb)
        refine mem_image.mpr ⟨(i, j), ?_, rfl⟩
        by_contra hij
        exact hn (to_regular e G (hreg i j hij))
      rw [count]
      exact (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)).trans hcard

end Sub.S4259s1
