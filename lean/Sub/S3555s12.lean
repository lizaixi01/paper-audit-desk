import Mathlib
import Audit.A3555
import Audit.A3555s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s12

open scoped Classical

private abbrev V := Fin 2 → ℝ
private abbrev W := EuclideanSpace ℝ (Fin 2)
private noncomputable def coordinates : V ≃ₗ[ℝ] W :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.symm

set_option maxHeartbeats 100000 in
private theorem ray_map (q v : V) :
    coordinates '' Audit.A3555.ray2 q v =
      Audit.A3555s12.halfLineFrom (coordinates q) (coordinates v) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [map_add, map_smul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨q + t • v, ⟨t, ht, rfl⟩, ?_⟩
    rw [map_add, map_smul]

set_option maxHeartbeats 100000 in
private theorem met_iff (q v : V) (s : Finset V) :
    (convexHull ℝ (↑(s.map coordinates.toEmbedding) : Set W) ∩
      Audit.A3555s12.halfLineFrom (coordinates q) (coordinates v)).Nonempty ↔
    (Audit.A3555.ray2 q v ∩ convexHull ℝ (s : Set V)).Nonempty := by
  have h := coordinates.toLinearMap.image_convexHull (s : Set V)
  change coordinates '' convexHull ℝ (s : Set V) =
    convexHull ℝ (coordinates '' (s : Set V)) at h
  rw [Finset.coe_map]
  change (convexHull ℝ (coordinates '' (s : Set V)) ∩
    Audit.A3555s12.halfLineFrom (coordinates q) (coordinates v)).Nonempty ↔ _
  rw [← h, ← ray_map q v, ← Set.image_inter coordinates.injective,
    Set.image_nonempty, Set.inter_comm (convexHull ℝ (s : Set V))]

set_option maxHeartbeats 100000 in
private theorem count_eq (P : Finset V) (q v : V) :
    ((P.powersetCard 2).filter (fun (s : Finset V) =>
      (Audit.A3555.ray2 q v ∩ convexHull ℝ (s : Set V)).Nonempty)).card =
      (Audit.A3555s12.segmentsMeetingRay (P.map coordinates.toEmbedding)
        (coordinates q) (coordinates v)).ncard := by
  let pred (s : Finset W) :=
    (convexHull ℝ (s : Set W) ∩
      Audit.A3555s12.halfLineFrom (coordinates q) (coordinates v)).Nonempty
  let F := ((P.map coordinates.toEmbedding).powersetCard 2).filter pred
  have seg : Audit.A3555s12.segmentsMeetingRay (P.map coordinates.toEmbedding)
        (coordinates q) (coordinates v) = (F : Set (Finset W)) := by
    apply Set.ext
    intro s
    change (s ⊆ P.map coordinates.toEmbedding ∧ s.card = 2 ∧ pred s) ↔ s ∈ F
    unfold F
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · exact fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · exact fun h => ⟨h.1.1, h.1.2, h.2⟩
  rw [seg, Set.ncard_coe_finset]
  unfold F
  rw [Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro s _
  exact (met_iff q v s).symm

set_option maxHeartbeats 100000 in
private theorem exposed_iff (P : Finset V) (q v : V) :
    Audit.A3555s12.exposedRay (P.map coordinates.toEmbedding) (coordinates q) (coordinates v) ↔
      v ≠ 0 ∧ Audit.A3555.IsExposed P q v := by
  unfold Audit.A3555s12.exposedRay Audit.A3555.IsExposed
  rw [← count_eq P q v, Finset.card_map, ne_eq, coordinates.map_eq_zero_iff]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3555.claim_12 ↔ Audit.A3555s12.claim_1 := by
  unfold Audit.A3555.claim_12 Audit.A3555s12.claim_1
  constructor
  · intro first n P hcard
    let S := P.map coordinates.symm.toEmbedding
    have mapped : S.map coordinates.toEmbedding = P :=
      (coordinates.toEquiv.finsetCongr).apply_symm_apply P
    rw [← mapped]
    by_cases hn : 0 < S.card
    · obtain ⟨q, hq⟩ := first S.card hn S rfl
      refine ⟨coordinates q, ?_⟩
      intro w hw
      rw [← coordinates.apply_symm_apply w] at hw
      have h := (exposed_iff S q (coordinates.symm w)).1 hw
      exact hq _ h.1 h.2
    · have hz : S.card = 0 := Nat.eq_zero_of_not_pos hn
      refine ⟨coordinates 0, ?_⟩
      intro w hw
      rw [← coordinates.apply_symm_apply w] at hw
      have h := ((exposed_iff S 0 (coordinates.symm w)).1 hw).2
      unfold Audit.A3555.IsExposed at h
      rw [hz, Nat.cast_zero, pow_two, mul_zero, zero_div] at h
      exact (not_lt_of_ge (Nat.cast_nonneg _)) h
  · intro second n hn P hcard
    obtain ⟨q, hq⟩ := second _ (P.map coordinates.toEmbedding) rfl
    refine ⟨coordinates.symm q, ?_⟩
    intro v hv hx
    apply hq (coordinates v)
    rw [← coordinates.apply_symm_apply q]
    exact (exposed_iff P (coordinates.symm q) v).2 ⟨hv, hx⟩

end Sub.S3555s12
