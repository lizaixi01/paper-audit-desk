import Mathlib
import Audit.A3330
import Audit.A3330s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s16

open Finset

private theorem count_rel {V : Type} [DecidableEq V] (Z : Finset V)
    (E : Finset (Finset V)) (v : V) (r : ℕ) :
    Z.powerset.filter (fun s => s.card = r ∧ insert v s ∈ E) =
    (Z.powersetCard r).filter (fun s => insert v s ∈ E) := by
  ext s
  simp only [mem_filter, mem_powersetCard, mem_powerset, and_assoc]

private theorem to_truncated (bound : Audit.A3330.claim_16) :
    Audit.A3330s16.claim_1 := by
  intro V inst dec r d E Z b _ _ _ hdeg _
  let n := Fintype.card V
  let f : V ≃ Fin n := Fintype.equivFin V
  let e := f.toEmbedding
  let g := (Finset.mapEmbedding e).toEmbedding
  have deg : ∀ t : Finset (Fin n), t.card = r →
      ((E.map g).filter (fun a => t ⊆ a)).card ≤ d := by
    intro t ht
    obtain ⟨s, rfl⟩ := f.finsetCongr.surjective t
    change (s.map e).card = r at ht
    rw [card_map] at ht
    rw [filter_map, card_map]
    change (E.filter (fun a => s.map e ⊆ a.map e)).card ≤ d
    simpa only [Finset.map_subset_map, Audit.A3330s16.rDegree] using hdeg s ht
  have transCount (v : V) :
      Audit.A3330.omegaCount (E.map g) (Z.map e) (e v) r =
      ((Z.powersetCard r).filter (fun s => insert v s ∈ E)).card := by
    unfold Audit.A3330.omegaCount
    rw [powersetCard_map, filter_map, card_map]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro s _
    change insert (e v) (s.map e) ∈ E.map g ↔ insert v s ∈ E
    rw [← map_insert]
    exact Finset.mem_map' g
  have h := bound n r d (E.map g) (Z.map e) deg
  have comp : (univ \ Z).map e = univ \ Z.map e := by
    rw [Finset.map_sdiff, Finset.map_univ_of_surjective f.surjective]
  rw [← comp, sum_map, card_map] at h
  refine le_trans ?_ h
  unfold Audit.A3330s16.hZ
  apply sum_le_sum
  intro v _
  rw [transCount]
  unfold Audit.A3330s16.omegaZ
  rw [count_rel]
  exact min_le_right _ _

private theorem smallRank {n r d : ℕ} (E : Finset (Finset (Fin n))) (Z : Finset (Fin n))
    (_hr : r < 2)
    (h : ∀ S : Finset (Fin n), S.card = r → (E.filter (fun e => S ⊆ e)).card ≤ d) :
    ∑ v ∈ univ \ Z, (Audit.A3330.omegaCount E Z v r : ℝ) ≤
      (d : ℝ) * (Z.card.choose r : ℝ) := by
  classical
  suffices ht : ∑ v ∈ univ \ Z, Audit.A3330.omegaCount E Z v r ≤ d * Z.card.choose r by
    exact_mod_cast ht
  have swap :
      ∑ v ∈ univ \ Z, Audit.A3330.omegaCount E Z v r =
      ∑ s ∈ Z.powersetCard r, ((univ \ Z).filter (fun v => insert v s ∈ E)).card := by
    simp only [Audit.A3330.omegaCount, Finset.card_filter]
    exact Finset.sum_comm
  rw [swap, Nat.mul_comm, ← Finset.card_powersetCard, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro s hs
  obtain ⟨hsZ,hsr⟩ := mem_powersetCard.mp hs
  refine le_trans ?_ (h s hsr)
  apply Finset.card_le_card_of_injOn (fun v => insert v s)
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).2, subset_insert v s⟩
  · intro a ha b hb hab
    have ha' : a ∉ s := fun x => (mem_sdiff.mp (mem_filter.mp ha).1).2 (hsZ x)
    change insert a s = insert b s at hab
    have hx : a ∈ insert b s := by rw [← hab]; exact mem_insert_self a s
    exact (mem_insert.mp hx).resolve_right ha'

private theorem from_truncated (bound : Audit.A3330s16.claim_1) :
    Audit.A3330.claim_16 := by
  intro n r d E Z hdeg
  by_cases hr : 2 ≤ r
  · let F := E.filter (fun e => e.card = r+1 ∧ ¬ e ⊆ Z)
    let b := ((Z.powersetCard r).card : ℝ) + 1
    have hF : F ⊆ E := filter_subset _ _
    have hs : ∀ s : Finset (Fin n), s.card = r → Audit.A3330s16.rDegree F s ≤ d := by
      intro s hs
      exact (card_le_card (filter_subset_filter _ hF)).trans (hdeg s hs)
    have hb : 0 < b := by unfold b; positivity
    have hu := bound (Fin n) r d F Z b hr hb
      (fun e he => (mem_filter.mp he).2.1) hs (fun e he => (mem_filter.mp he).2.2)
    refine le_trans ?_ hu
    unfold Audit.A3330s16.hZ
    apply sum_le_sum
    intro v hv
    have hvZ := (mem_sdiff.mp hv).2
    unfold Audit.A3330s16.omegaZ Audit.A3330.omegaCount
    rw [count_rel]
    apply le_min
    · have hx : ((((Z.powersetCard r).filter (fun s => insert v s ∈ E)).card : ℕ) : ℝ) ≤
          ((Z.powersetCard r).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      exact hx.trans (le_add_of_nonneg_right zero_le_one)
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro s hs'
      obtain ⟨hm,he⟩ := mem_filter.mp hs'
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hm
      have hvs : v ∉ s := fun x => hvZ (hsub x)
      refine mem_filter.mpr ⟨hm, mem_filter.mpr ⟨he, ?_, fun h => hvZ (h (mem_insert_self v s))⟩⟩
      rw [card_insert_of_notMem hvs, hcard]
  · exact smallRank E Z (by omega) hdeg

theorem solution : Audit.A3330.claim_16 ↔ Audit.A3330s16.claim_1 :=
  ⟨to_truncated, from_truncated⟩

end Sub.S3330s16
