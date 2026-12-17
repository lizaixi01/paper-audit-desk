import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Audit.A3397
import Audit.A3397s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3397s5

open scoped RealInnerProductSpace

private theorem delta_set {m p : ℕ}
    (F : Audit.A3397.Vec m →ₗ[ℝ] Audit.A3397.Vec p) (s : ℕ) :
    {r : ℝ | Audit.A3397.RIP F s r} = {r : ℝ | Audit.A3397s5.isometryBounds F s r} := by
  ext r
  change Audit.A3397.RIP F s r ↔ Audit.A3397s5.isometryBounds F s r
  unfold Audit.A3397.RIP Audit.A3397s5.isometryBounds Audit.A3397.Sparse
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun T c hs hc => h c ⟨T, hs, hc⟩⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun c ⟨T, hs, hc⟩ => h T c hs hc⟩

private theorem theta_set {m p : ℕ}
    (F : Audit.A3397.Vec m →ₗ[ℝ] Audit.A3397.Vec p) (s t : ℕ) :
    {r : ℝ | Audit.A3397.ROP F s t r} =
      {r : ℝ | Audit.A3397s5.orthogonalityBounds F s t r} := by
  ext r
  change Audit.A3397.ROP F s t r ↔ Audit.A3397s5.orthogonalityBounds F s t r
  unfold Audit.A3397.ROP Audit.A3397s5.orthogonalityBounds
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun T E c e hd hT hE hc he => h T E hT hE hd.symm c e hc he⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun T E hT hE hd c e hc he => h T E c e hd.symm hT hE hc he⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3397.claim_5 ↔ Audit.A3397s5.claim_1 := by
  unfold Audit.A3397.claim_5 Audit.A3397s5.claim_1 Audit.A3397.Delta Audit.A3397.Theta
  constructor
  · rintro ⟨K, h⟩
    refine ⟨K, ?_⟩
    intro m p s t F d a b hs ht hst hss hd hδ ha hb
    rw [← delta_set] at hδ
    rw [← theta_set] at ha hb
    obtain ⟨hK, witnesses⟩ := h m p s t F d a b hs ht hss hst hδ ha hb hd
    refine ⟨hK, ?_⟩
    intro T c hc hT
    obtain ⟨w, _, hmatch, hnorm, E, hdisjoint, hE, houtside, hl2⟩ := witnesses T c hT hc
    exact ⟨w, E, hmatch, hdisjoint.symm, hE,
      fun j hjT hjE => houtside j (fun hj => (Finset.mem_union.mp hj).elim hjT hjE), hl2, hnorm⟩
  · rintro ⟨K, h⟩
    refine ⟨K, ?_⟩
    intro m p s t F d a b hs ht hss hst hδ ha hb hd
    rw [delta_set] at hδ
    rw [theta_set] at ha hb
    obtain ⟨hK, witnesses⟩ := h m p s t F d a b hs ht hst hss hd hδ ha hb
    refine ⟨hK, ?_⟩
    intro T c hT hc
    obtain ⟨w, E, hmatch, hdisjoint, hE, houtside, hl2, hnorm⟩ := witnesses T c hc hT
    let A := LinearMap.range F
    let u := A.starProjection w
    have same (j : Fin m) :
        ⟪u, Audit.A3397.column F j⟫ = ⟪w, Audit.A3397.column F j⟫ := by
      have hv : Audit.A3397.column F j ∈ A := ⟨EuclideanSpace.single j 1, rfl⟩
      have hzero := A.starProjection_inner_eq_zero w (Audit.A3397.column F j) hv
      rw [inner_sub_left] at hzero
      exact (sub_eq_zero.mp hzero).symm
    refine ⟨u, A.starProjection_apply_mem w, ?_,
      (A.norm_starProjection_apply_le w).trans hnorm, E, hdisjoint.symm, hE, ?_, ?_⟩
    · intro j hj
      rw [same j]
      exact hmatch j hj
    · intro j hj
      rw [same j]
      exact houtside j (fun hjT => hj (Finset.mem_union_left _ hjT))
        (fun hjE => hj (Finset.mem_union_right _ hjE))
    · have sum_eq : (∑ j ∈ E, |⟪u, Audit.A3397.column F j⟫| ^ 2) =
          (∑ j ∈ E, |⟪w, Audit.A3397.column F j⟫| ^ 2) := by
        exact Finset.sum_congr rfl (fun j _ => congrArg (fun x : ℝ => |x| ^ 2) (same j))
      rw [sum_eq]
      exact hl2

end Sub.S3397s5
