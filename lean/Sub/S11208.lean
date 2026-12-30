import Audit.A10905
import Audit.A10905s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11208

open scoped Topology
open Audit.A10905

theorem solution : Audit.A10905.claim_2 ↔ Audit.A10905s2.claim_1 := by
  constructor
  · intro h d m f c w W hw hl hf hc hli
    change {y | f w ≤ f y} ∈ 𝓝[W] w at hl
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hl
    have he : eqMin f c w := by
      refine ⟨hw, r, hr, ?_⟩
      intro y hy hyr
      exact hsub (show y ∈ Metric.ball w r ∩ W from
        ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]), hy⟩)
    exact h d m f c w he hf hc hli
  · intro h d m f c w he hf hc hli
    obtain ⟨hw, r, hr, hrw⟩ := he
    let W := {x | ∀ i, c i x = 0}
    have hl : IsLocalMinOn f W w := by
      change {y | f w ≤ f y} ∈ 𝓝[W] w
      refine Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, ?_⟩
      intro y hy
      apply hrw y hy.2
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hy.1
    exact h d m f c w hw hl hf hc hli

end Sub.S11208
