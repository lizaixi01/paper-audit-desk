import Audit.A2765
import Audit.A2765s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2765s3

open SimpleGraph Finset
open scoped Classical symmDiff

theorem coloringBridge {m : ℕ} (F : SimpleGraph (Fin m)) (k : ℕ) :
    F.Colorable k ↔ Audit.A2765s3.isPartiteGraph F k := by
  unfold SimpleGraph.Colorable Audit.A2765s3.isPartiteGraph
  constructor
  · rintro ⟨c⟩
    exact ⟨c,fun _ _ h => c.valid h⟩
  · rintro ⟨c,hc⟩
    exact ⟨Coloring.mk c (fun {u v} h => hc u v h)⟩

theorem containsBridge {m n : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) :
    F ⊑ G ↔ Audit.A2765s3.containsGraph F G := by
  unfold Audit.A2765s3.containsGraph
  constructor
  · rintro ⟨f⟩
    exact ⟨f,f.injective,fun _ _ h => f.toHom.map_adj h⟩
  · rintro ⟨f,hi,hf⟩
    exact ⟨⟨⟨f,fun {u v} h => hf u v h⟩,hi⟩⟩

theorem turanBridge (n r : ℕ) :
    SimpleGraph.turanGraph n r = Audit.A2765s3.turanGraph r n := by
  apply SimpleGraph.ext
  funext a b
  rfl

theorem edgeCountBridge {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card = Audit.A2765s3.edgeCount G := by
  rfl

theorem edgeDiffBridge {n : ℕ} (G H : SimpleGraph (Fin n)) :
    (symmDiff G.edgeFinset H.edgeFinset).card = Audit.A2765s3.edgeDifference G H := by
  rfl

theorem differsBridge (r n : ℕ) (G : SimpleGraph (Fin n)) (δ : ℝ) :
    (∃ H : SimpleGraph (Fin n), Nonempty (H ≃g SimpleGraph.turanGraph n r) ∧
      ((symmDiff G.edgeFinset H.edgeFinset).card : ℝ) < δ * (n : ℝ)^2) ↔
    Audit.A2765s3.differsFromTuran r n G δ := by
  unfold Audit.A2765s3.differsFromTuran
  constructor
  · rintro ⟨H,⟨iso⟩,hsize⟩
    let p : Fin n ≃ Fin n := iso.symm.toEquiv
    have hg : (Audit.A2765s3.turanGraph r n).map p = H := by
      rw [← turanBridge n r]
      apply SimpleGraph.ext
      funext a b
      apply propext
      have hp : p (iso a) = a := iso.symm_apply_apply a
      have hq : p (iso b) = b := iso.symm_apply_apply b
      have hmap := (SimpleGraph.Iso.map p (SimpleGraph.turanGraph n r)).map_adj_iff (v := iso a) (w := iso b)
      change ((SimpleGraph.turanGraph n r).map p).Adj (p (iso a)) (p (iso b)) ↔
        (SimpleGraph.turanGraph n r).Adj (iso a) (iso b) at hmap
      rw [hp,hq] at hmap
      exact hmap.trans iso.map_adj_iff
    refine ⟨p,?_⟩
    rw [hg, ← edgeDiffBridge G H]
    exact hsize
  · rintro ⟨p,hp⟩
    let H := (Audit.A2765s3.turanGraph r n).map p
    have hi : Nonempty (H ≃g SimpleGraph.turanGraph n r) := by
      rw [turanBridge n r]
      exact ⟨(SimpleGraph.Iso.map p (Audit.A2765s3.turanGraph r n)).symm⟩
    refine ⟨H,hi,?_⟩
    rw [edgeDiffBridge G H]
    exact hp

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2765.claim_3 ↔ Audit.A2765s3.claim_1 := by
  unfold Audit.A2765.claim_3 Audit.A2765s3.claim_1
  constructor
  · intro h r hr m F hF δ hδ
    obtain ⟨ε,hε,hG⟩ := h r hr m F ((coloringBridge F (r+1)).mpr hF) δ hδ
    refine ⟨ε,hε,fun n G hg => ?_⟩
    rw [← edgeCountBridge G] at hg
    exact (or_congr (containsBridge F G) (differsBridge r n G δ)).mp (hG n G hg)
  · intro h r hr m F hF δ hδ
    obtain ⟨ε,hε,hG⟩ := h r hr m F ((coloringBridge F (r+1)).mp hF) δ hδ
    refine ⟨ε,hε,fun n G hg => ?_⟩
    rw [edgeCountBridge G] at hg
    exact (or_congr (containsBridge F G) (differsBridge r n G δ)).mpr (hG n G hg)

end Sub.S2765s3
