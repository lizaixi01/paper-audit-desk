import Mathlib
import Audit.A7552

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9250

open Set Filter Topology MeasureTheory
open Audit.A7552

theorem prove_claim_2 : Audit.A7552.claim_2 := by
  intro κ hκ
  obtain ⟨hcont, hmono, hκ0, hmaps, hlim⟩ := hκ
  refine ⟨hmaps, hmono.injOn, ?_⟩
  intro y hy
  obtain ⟨hy0, hy1⟩ := hy
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · exact ⟨0, mem_Ici.mpr le_rfl, hκ0⟩
  · have hev : ∀ᶠ X : ℝ in atTop, y < κ X := hlim.eventually (Ioi_mem_nhds hy1)
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
    set X : ℝ := max X₀ 0 with hX
    have hXnn : 0 ≤ X := le_max_right _ _
    have hκX : y < κ X := hX₀ X (le_max_left _ _)
    have hcontX : ContinuousOn κ (Icc 0 X) :=
      hcont.mono (fun z hz => mem_Ici.mpr hz.1)
    have hyIcc : y ∈ Icc (κ 0) (κ X) := ⟨by rw [hκ0]; exact hy0, hκX.le⟩
    obtain ⟨x, hxIcc, hκx⟩ := intermediate_value_Icc hXnn hcontX hyIcc
    exact ⟨x, mem_Ici.mpr hxIcc.1, hκx⟩

end Sub.S9250
