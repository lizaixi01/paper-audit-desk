import Audit.A2900
import Audit.A2900s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2900s1

open Metric

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2900.claim_1 ↔ Audit.A2900s1.claim_1 := by
  unfold Audit.A2900.claim_1 Audit.A2900s1.claim_1 Audit.A2900.IsCoarselyLipschitz
  constructor
  · intro h K n hK hn
    obtain ⟨C,hC⟩ := h K n hK hn
    refine ⟨C,?_⟩
    intro f hl hp y
    have hp' : IsProperMap f := isProperMap_iff_isCompact_preimage.mpr ⟨hp.1,fun S => hp.2 S⟩
    have hb := hC f hl hp'
    rw [hausdorffEDist_comm] at hb
    exact (infEDist_le_hausdorffEDist_of_mem (Set.mem_univ y)).trans hb
  · intro h K n hK hn
    obtain ⟨C,hC⟩ := h K n hK hn
    refine ⟨C,?_⟩
    intro f hl hp
    have hh := isProperMap_iff_isCompact_preimage.mp hp
    have hforall : ∀ y, infEDist y (Set.range f) ≤ ENNReal.ofReal C :=
      hC f hl ⟨hh.1,fun S hs => hh.2 (K := S) hs⟩
    exact hausdorffEDist_le_of_infEDist
      (fun y _ => by rw [infEDist_zero_of_mem (Set.mem_univ y)]; exact bot_le)
      (fun y _ => hforall y)

end Sub.S2900s1
