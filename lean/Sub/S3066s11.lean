import Audit.A3066
import Audit.A3066s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3066s11

open MeasureTheory

def toLaw (h : Audit.A3066s11.Classifier) : Audit.A3066.Law where
  m := h.distribution
  y := h.positives
  sub := h.positives_le
  prob := h.probability
  u := h.rate
  pos := h.rate_pos
  lt := h.rate_lt_one
  base := h.positive_mass
  gap := h.calibration
  upper := fun f hf => h.calibration_spec.2 ⟨f,hf.1,hf.2,rfl⟩
  attain := by
    obtain ⟨f,hm,hb,he⟩ := h.calibration_spec.1
    exact ⟨f,⟨hm,hb⟩,he⟩

def fromLaw (h : Audit.A3066.Law) : Audit.A3066s11.Classifier where
  distribution := h.m
  positives := h.y
  positives_le := h.sub
  probability := h.prob
  rate := h.u
  rate_pos := h.pos
  rate_lt_one := h.lt
  positive_mass := h.base
  calibration := h.gap
  calibration_spec := by
    constructor
    · obtain ⟨f,hf,he⟩ := h.attain
      exact ⟨f,hf.1,hf.2,he⟩
    · rintro x ⟨f,hm,hb,he⟩
      rw [← he]
      exact h.upper f ⟨hm,hb⟩

def toWeights (w : Audit.A3066s11.Weights) : Audit.A3066.Price :=
  ⟨w.positiveError,w.negativeError,w.positiveWeight,w.negativeWeight,w.oneStrict⟩

def fromWeights (w : Audit.A3066.Price) : Audit.A3066s11.Weights :=
  ⟨w.a,w.b,w.ha,w.hb,w.nz⟩

def toRule (r : Audit.A3066s11.CostRule) : Audit.A3066.PairS :=
  ⟨toWeights r.populationOne,toWeights r.populationTwo⟩

def fromRule (r : Audit.A3066.PairS) : Audit.A3066s11.CostRule :=
  ⟨fromWeights r.left,fromWeights r.right⟩

theorem distinct_iff (h k : Audit.A3066s11.Classifier) (r s : Audit.A3066s11.CostRule) :
    Audit.A3066.distinctS (toRule r) (toRule s) (toLaw h) (toLaw k) ↔
      Audit.A3066s11.differentRules h k r s := by
  unfold Audit.A3066.distinctS Audit.A3066s11.differentRules
  constructor
  · intro hne hall
    apply hne
    intro x y hx hy
    exact hall (fromLaw x) (fromLaw y) hx hy
  · intro hne hall
    apply hne
    intro x y hx hy
    exact hall (toLaw x) (toLaw y) hx hy

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3066.claim_11 ↔ Audit.A3066s11.claim_1 := by
  unfold Audit.A3066.claim_11 Audit.A3066s11.claim_1
  constructor
  · intro H D M hD
    obtain ⟨L,hL⟩ := H D M hD
    refine ⟨L,?_⟩
    intro h k r s δcal δcost hrate hc1 hc2 hne he1 he2 hm
    exact hL (toLaw h) (toLaw k) (toRule r) (toRule s) δcal δcost hrate hc1 hc2
      ((distinct_iff h k r s).mpr hne) he1 he2 hm
  · intro H D M hD
    obtain ⟨L,hL⟩ := H D M hD
    refine ⟨L,?_⟩
    intro h k r s δcal δcost hrate hc1 hc2 hne he1 he2 hm
    exact hL (fromLaw h) (fromLaw k) (fromRule r) (fromRule s) δcal δcost hrate hc1 hc2
      ((distinct_iff (fromLaw h) (fromLaw k) (fromRule r) (fromRule s)).mp hne) he1 he2 hm

end Sub.S3066s11
