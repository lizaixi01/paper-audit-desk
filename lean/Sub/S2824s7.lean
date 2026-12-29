import Mathlib
import Audit.A2824
import Audit.A2824s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s7

open Audit.A2824 Audit.A2824s7

private theorem lipOne {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    LipschitzWith 1 f ↔ ∀ x y, dist (f x) (f y) ≤ dist x y := by
  simp only [lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul]

private theorem injectiveMetric (Y : Type) [MetricSpace Y] :
    IsInjectiveMetric Y ↔ IsInjDist Y dist := by
  constructor
  · intro h B _ S f hf
    obtain ⟨g,hg,t⟩ := h B S f ((lipOne f).mpr hf)
    exact ⟨g,t,(lipOne g).mp hg⟩
  · intro h B _ S f hf
    obtain ⟨g,t,hg⟩ := h B S f ((lipOne f).mp hf)
    exact ⟨g,(lipOne g).mpr hg,t⟩

private theorem subtypeDist {X : Type} {p q : (X → ℝ) → Prop} (h : p = q) :
    IsInjDist {f // p f} (fun f g => ⨆ x : X, |f.1 x - g.1 x|) ↔
    IsInjDist {f // q f} (fun f g => ⨆ x : X, |f.1 x - g.1 x|) := by
  subst q
  rfl

private theorem deltaEq (X : Type) [MetricSpace X] [Nonempty X] :
    IsInjectiveMetric (Delta1Space X) ↔ IsInjDist (DlType X)
      (fun f g => ⨆ x : X, |f.1 x - g.1 x|) := by
  refine (injectiveMetric (Delta1Space X)).trans
    (subtypeDist (p := fun f => f ∈ Delta1Set X)
      (q := fun f => DPred X f ∧ ∀ x y, |f x - f y| ≤ dist x y) ?_)
  funext f
  apply propext
  change (DPred X f ∧ LipschitzWith 1 f) ↔ _
  rw [lipOne]
  simp only [Real.dist_eq]

theorem solution : Audit.A2824.claim_7 ↔ Audit.A2824s7.claim_1 := by
  constructor
  · intro h X _ _
    exact ⟨(deltaEq X).mp (h X).1,(injectiveMetric (ExtremalSpace X)).mp (h X).2⟩
  · intro h X _ _
    exact ⟨(deltaEq X).mpr (h X).1,(injectiveMetric (ExtremalSpace X)).mpr (h X).2⟩

end Sub.S2824s7
