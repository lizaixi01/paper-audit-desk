import Mathlib
import Audit.A3307
import Audit.A3307s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s28

open Audit.A3307
open Audit.A3307s28

open MeasureTheory

theorem compactBridge {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (T : Y → Y) (f : Y → ℂ) :
    mCompact μ T f ↔ compactAlongMeasure μ T f := by
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    intro ε hε
    obtain ⟨K, hK⟩ := h ε hε
    refine ⟨K.val, K.property, ?_⟩
    intro m hm'
    obtain ⟨k, hk, he⟩ := hK ⟨m, hm'⟩
    exact ⟨k.val, k.property, hk, he⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    intro ε hε
    obtain ⟨K, hK, h'⟩ := h ε hε
    refine ⟨⟨K,hK⟩, ?_⟩
    intro m
    obtain ⟨k,hk,hkK,he⟩ := h' m.val m.property
    exact ⟨⟨k,hk⟩,hkK,he⟩

theorem solution : Audit.A3307.claim_28 ↔ Audit.A3307s28.claim_1 := by
  constructor
  · intro h X m t c b μ p T hT
    obtain ⟨hc,ha,ho⟩ := h X μ T hT.2
    have tr := compactBridge μ T
    refine ⟨fun z => (tr _).mp (hc z), fun f hf =>
      (tr _).mp (ha f ((tr f).mpr hf)), ?_⟩
    intro f g rf rg cf cg
    have hr : ∀ᵐ x ∂μ, (f x).im = 0 ∧ (g x).im = 0 := Filter.Eventually.and rf rg
    obtain ⟨hmin,hmax⟩ := ho f g ((tr f).mpr cf) ((tr g).mpr cg) hr
    exact ⟨(tr _).mp hmin, (tr _).mp hmax⟩
  · intro h X t c m b μ p T hT
    obtain ⟨hc,ha,ho⟩ := h X μ T ⟨hT.measurable, hT⟩
    have tr := compactBridge μ T
    refine ⟨fun z => (tr _).mpr (hc z), fun f hf =>
      (tr _).mpr (ha f ((tr f).mp hf)), ?_⟩
    intro f g cf cg hr
    have rf : isRealValued μ f := hr.mono fun _ hx => hx.1
    have rg : isRealValued μ g := hr.mono fun _ hx => hx.2
    obtain ⟨hmin,hmax⟩ := ho f g rf rg ((tr f).mp cf) ((tr g).mp cg)
    exact ⟨(tr _).mpr hmin, (tr _).mpr hmax⟩

end Sub.S3307s28
