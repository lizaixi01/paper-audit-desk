import Mathlib
import Audit.A5582

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7223

abbrev counterDiagram : Audit.A5582.CoorientedFrontDiagram where
  Crossing := Fin 2
  Arc := Fin 5
  Region := Fin 4
  sideRegion := fun a b => if b then ![1, 2, 3, 3, 3] a else ![0, 0, 1, 2, 0] a
  coorient := ![false, true, true, false, false]
  isClosed := fun a => a = 4
  spokeArc := ![![1, 3, 2, 0], ![1, 0, 2, 3]]
  spokeOut := ![![false, false, true, true], ![true, false, false, true]]
  sectorRegion := ![![2, 3, 1, 0], ![0, 1, 3, 2]]
  closed_not_spoke := by decide
  open_two_ends := by decide
  sector_on_left_of_out := by decide
  sector_on_right_of_next := by decide
  region_surjective := by decide
  open_arc_out_opposite := by decide
  strand_coorient_through := by decide

abbrev counterLabel : Fin 4 → Audit.A5582.RegionLabel :=
  ![Audit.A5582.RegionLabel.null, Audit.A5582.RegionLabel.white,
    Audit.A5582.RegionLabel.black, Audit.A5582.RegionLabel.null]

theorem solution : ¬ Audit.A5582.claim_2 := by
  intro h
  have hmain := h counterDiagram (by
    unfold Audit.A5582.EveryRegionAbutsCrossing Audit.A5582.abutsCrossing
    decide)
  have h123 : Audit.A5582.IsAlternatingColoring123 counterDiagram counterLabel := by
    unfold Audit.A5582.IsAlternatingColoring123 Audit.A5582.boundaryInward
      Audit.A5582.boundaryOutward Audit.A5582.nullAlternates Audit.A5582.abutsCrossing
      Audit.A5582.coorientInto
    decide
  have h4 := hmain.2 counterLabel h123
  have hnot : ¬ Audit.A5582.sharesBorder counterDiagram 0 3 :=
    h4.2 0 3 (by decide) (by decide) (by decide)
  have hyes : Audit.A5582.sharesBorder counterDiagram 0 3 :=
    ⟨4, false, by decide, by decide⟩
  exact hnot hyes

end Sub.S7223
