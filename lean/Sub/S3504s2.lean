import Audit.A3504
import Audit.A3504s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3504s2

open MeasureTheory

theorem derived_iff {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] (μ : Measure Ω)
    (X : Ω → U) (Y A f g : Ω → Fin 2) :
    Audit.A3504.IsDerivedFromBin μ X Y A f g ↔ Audit.A3504s2.postprocessed μ X Y A f g := by
  unfold Audit.A3504.IsDerivedFromBin Audit.A3504s2.postprocessed
  constructor
  · intro h a b c y S hS
    exact h S hS c b a y
  · intro h S hS c b a y
    exact h a b c y S hS

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3504.claim_2 ↔ Audit.A3504s2.claim_1 := by
  unfold Audit.A3504.claim_2 Audit.A3504s2.claim_1
  constructor
  · intro h Ω U _ _ μ _ X Y A f g hX hY hA hf hg hpos
    have hp := h Ω U μ X Y A f g hX hY hA hf hg hpos
    exact (hp.symm).trans (derived_iff μ X Y A f g)
  · intro h Ω U _ _ μ _ X Y A f g hX hY hA hf hg hpos
    have hp := h Ω U μ X Y A f g hX hY hA hf hg hpos
    exact (derived_iff μ X Y A f g).trans hp.symm

end Sub.S3504s2
