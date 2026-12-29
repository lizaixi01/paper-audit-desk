import Mathlib
import Audit.A10234
import Audit.A10234s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s24

open Audit.A10234 Audit.A10234s24 MeasureTheory Real Filter
open scoped Topology

private theorem sameG (d : ℕ) (hd : 0 < d) :
    gFunc d hd = smallG d ⟨0,hd⟩ := by
  funext y
  unfold gFunc smallG
  rw [show Metric.ball (0 : EuclideanSpace ℝ (Fin d)) y = {z : Vec d | ‖z‖ < y} by
    ext; simp [Metric.mem_ball, Real.dist_eq],add_comm (1:ℝ)]
  rfl

private theorem posG (d : ℕ) (hd : 0 < d) (y : ℝ) : 0 ≤ smallG d ⟨0,hd⟩ y := by
  unfold smallG
  exact integral_nonneg (fun z => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity))

private theorem vanG (d : ℕ) (hd : 0 < d) {y : ℝ} (hy : y ≤ 0) :
    smallG d ⟨0,hd⟩ y = 0 := by
  unfold smallG
  rw [show {z : Vec d | ‖z‖ < y} = ∅ by
    ext z; simp [not_lt.mpr (hy.trans (norm_nonneg z))]]
  simp

theorem solution : Audit.A10234.claim_24 ↔ Audit.A10234s24.claim_1 := by
  constructor
  · intro h p hp
    rw [sameG]
    obtain ⟨hg,hlim⟩ := h p hp
    refine ⟨?_,hlim.mono_left nhdsWithin_le_nhds⟩
    intro y _
    rw [abs_of_nonneg (hg y).1]
    exact (hg y).2
  · intro h p hp
    obtain ⟨hg,hlim⟩ := h p hp
    rw [sameG] at hg hlim
    constructor
    · intro y
      have upper (z : ℝ) (hz : 0 < z) : smallG p ⟨0,hp⟩ z ≤ cd p :=
        (le_abs_self _).trans (hg z hz)
      refine ⟨posG p hp y,?_⟩
      rcases lt_or_ge 0 y with e|e
      · exact upper y e
      · rw [vanG p hp e]
        exact (posG p hp 1).trans (upper 1 one_pos)
    · have left : Tendsto (smallG p ⟨0,hp⟩) (𝓝[Set.Iic 0] 0) (𝓝 0) := by
        exact tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin
          fun _ hy => (vanG _ _ hy).symm)
      have u := left.sup hlim
      rwa [← nhdsWithin_union, Set.Iic_union_Ioi,nhdsWithin_univ] at u

end Sub.S10234s24
