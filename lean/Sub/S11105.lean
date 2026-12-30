import Mathlib
import Audit.A10905
import Audit.A10905s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11105

open Audit.A10905 Audit.A10905s12
open scoped Topology

theorem ljUnit {d : ℕ} (x : OptVec d) : ‖x‖ = 1 ↔ feasible x.ofLp := by
  unfold feasible
  rw [← EuclideanSpace.real_norm_sq_eq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg x]

theorem ljNorm {d : ℕ} (x : OptVec d) : ‖x‖ = length₂ x.ofLp := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, length₂]

theorem ljLocal {d : ℕ} (x : OptVec d) : sphereMinimum x ↔ localMinimum x.ofLp := by
  unfold sphereMinimum localMinimum
  rw [ljUnit]
  apply and_congr_right
  intro _
  change {y | fourthLoss x ≤ fourthLoss y} ∈ 𝓝[{y | ‖y‖ = 1}] x ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨r,hr,fun y hy hyx => ?_⟩
    let w : OptVec d := WithLp.toLp 2 y
    have h1 := (ljUnit w).mpr hy
    have h2 : w ∈ Metric.ball x r := by
      rw [Metric.mem_ball,dist_eq_norm,ljNorm]
      exact hyx
    exact h ⟨h2,h1⟩
  · rintro ⟨r,hr,h⟩
    refine ⟨r,hr,?_⟩
    rintro y ⟨hyx,hy⟩
    rw [Metric.mem_ball,dist_eq_norm,ljNorm] at hyx
    exact h y.ofLp ((ljUnit y).mp hy) hyx

theorem solution : Audit.A10905.claim_12 ↔ Audit.A10905s12.claim_1 := by
  constructor
  · intro h d hd ep e delta x hx hg hc
    let w : OptVec d := WithLp.toLp 2 x
    obtain ⟨z,hz,hw,hl⟩ := h d hd w ((ljUnit w).mpr hx) (by rw [ljNorm]; exact hg) hc
    rw [ljNorm] at hw
    refine ⟨z.ofLp,(ljLocal z).mp hz,hw,?_⟩
    intro y hy hyz v ht hv
    let u : OptVec d := WithLp.toLp 2 y
    let b : OptVec d := WithLp.toLp 2 v
    exact hl u ((ljUnit u).mpr hy) (by rw [ljNorm]; exact hyz) b ht (by rw [ljNorm]; exact hv)
  · intro h d hd x hx hg hc
    rw [ljNorm] at hg
    obtain ⟨z,hz,hx',hl⟩ := h d hd x.ofLp ((ljUnit x).mp hx) hg hc
    let w : OptVec d := WithLp.toLp 2 z
    refine ⟨w,(ljLocal w).mpr hz,by rw [ljNorm]; exact hx',?_⟩
    intro y hy hyw v ht hv
    rw [ljNorm] at hyw hv
    exact hl y.ofLp ((ljUnit y).mp hy) hyw v.ofLp ht hv

end Sub.S11105
