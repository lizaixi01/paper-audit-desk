import Audit.A3081
import Audit.A3081s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s31

open Finset

theorem uniform_iff (n r : ℕ) (F : Finset (Finset ℕ)) :
    Audit.A3081.uniformFam n r F ↔ Audit.A3081s31.uniform n r F := by
  unfold Audit.A3081.uniformFam Audit.A3081.layer Audit.A3081.initialN Audit.A3081s31.uniform
  exact ⟨fun h _ ha => Finset.mem_powersetCard.mp (h ha),
    fun h _ ha => Finset.mem_powersetCard.mpr (h _ ha)⟩

theorem shifted_iff (n : ℕ) (F : Finset (Finset ℕ)) :
    Audit.A3081.shiftedF n F ↔ Audit.A3081s31.shifted n F := by
  unfold Audit.A3081.shiftedF Audit.A3081.shiftedFrom Audit.A3081s31.shifted
  constructor
  · intro h i j a b c
    exact h a b c
  · intro h i j a b c
    exact h i j a b c

theorem meets_iff (F : Finset (Finset ℕ)) :
    Audit.A3081.meetsFam F ↔ Audit.A3081s31.intersecting F := by
  constructor
  · intro h A ha B hb
    exact h ha hb
  · intro h A ha B hb
    exact h A ha B hb

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3081.claim_31 ↔ Audit.A3081s31.claim_1 := by
  unfold Audit.A3081.claim_31 Audit.A3081s31.claim_1
  constructor
  · intro h n r hnr F hshift hmeet hF A hA h1
    obtain ⟨h0,hn,hstep⟩ := h n r hnr.1 hnr.2 F ((uniform_iff n r F).mpr hF)
      ((shifted_iff n F).mpr hshift) ((meets_iff F).mpr hmeet) A hA h1
    exact ⟨hstep,h0,hn⟩
  · intro h n r hr hn F hF hshift hmeet A hA h1
    obtain ⟨hstep,h0,hN⟩ := h n r ⟨hr,hn⟩ F ((shifted_iff n F).mp hshift)
      ((meets_iff F).mp hmeet) ((uniform_iff n r F).mp hF) A hA h1
    exact ⟨h0,hN,hstep⟩

end Sub.S3081s31
