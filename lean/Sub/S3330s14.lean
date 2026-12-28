import Mathlib
import Audit.A3330
import Audit.A3330s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s14

theorem solution : Audit.A3330.claim_14 ↔ Audit.A3330s14.claim_1 := by
  classical
  constructor
  · intro h n r t E R hr hrgraph _ hR ht
    exact (h n r (by omega) E R hR hrgraph).trans ht
  · intro h n r hr E R hR he
    by_cases h1 : r = 1
    · subst r
      have R0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
      subst R
      simp only [Finset.empty_subset, Finset.filter_true, Finset.sdiff_empty]
      have disj : (E : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e) := by
        intro a ha b hb hne
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (he a ha)
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (he b hb)
        exact Finset.disjoint_singleton.mpr (fun e => hne (e ▸ rfl))
      rw [Finset.card_biUnion disj]
      calc
        _ = ∑ _e ∈ E, 1 := Finset.sum_congr rfl (fun e he' => he e he')
        _ = _ := by simp
    let H := E.filter fun e => R ⊆ e
    have hgraph : Audit.A3330s14.IsRGraph n r H :=
      fun e he' => he e (Finset.mem_filter.mp he').1
    have hind : Audit.A3330s14.HasIndependentNeighborhoods n r H := by
      intro S hS e hem hsub
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
      have hxe : x ∈ e := (Finset.mem_filter.mp hem).2 hx
      have hxS : x ∉ S := by
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp (hsub hxe)
        exact (Finset.mem_sdiff.mp ha).2
      have esub : e ⊆ {x} := by
        intro y hy
        obtain ⟨f, hf, hyf⟩ := Finset.mem_biUnion.mp (hsub hy)
        obtain ⟨fH, sf⟩ := Finset.mem_filter.mp hf
        have xf : x ∈ f := (Finset.mem_filter.mp fH).2 hx
        have hfsize := hgraph f fH
        have ef : insert x S = f := by
          apply Finset.eq_of_subset_of_card_le (Finset.insert_subset xf sf)
          rw [Finset.card_insert_of_notMem hxS]
          omega
        have ymem : y ∈ insert x S := ef.symm ▸ (Finset.mem_sdiff.mp hyf).1
        exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp ymem).resolve_right
          (Finset.mem_sdiff.mp hyf).2)
      have hn := Finset.card_le_card esub
      rw [Finset.card_singleton, hgraph e hem] at hn
      omega
    have hh := h n r _ H R (by omega) hgraph hind hR rfl
    unfold Audit.A3330s14.edgeCodegree Audit.A3330s14.neighborVertices at hh
    have Hfix : (H.filter fun e => R ⊆ e) = H :=
      Finset.filter_true_of_mem (fun e hmem => (Finset.mem_filter.mp hmem).2)
    rw [Hfix] at hh
    exact hh

end Sub.S3330s14
