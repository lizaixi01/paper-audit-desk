import Mathlib
import Audit.A2824
import Audit.A2824s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s18

theorem solution : Audit.A2824.claim_18 ↔ Audit.A2824s18.claim_1 := by
  constructor
  · intro h X _ f hD x y x' y' hxy hx'y'
    have e1 : s(x, y) ∈ Audit.A2824.edgeSet f := hxy
    have e2 : s(x', y') ∈ Audit.A2824.edgeSet f := hx'y'
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
    · exact h X f x y x' y' hD e1 e2 (Or.inl hc)
    · exact h X f x y x' y' hD e1 e2 (Or.inr (Or.inl hc))
    · exact h X f x y x' y' hD e1 e2 (Or.inr (Or.inr (Or.inl hc)))
    · exact h X f x y x' y' hD e1 e2 (Or.inr (Or.inr (Or.inr hc)))
  · intro h X _ f x y x' y' hD e1 e2 hor
    have hD' : ∀ a b : X, f a + f b ≥ dist a b := hD
    have e1' : Audit.A2824s18.InA f x y := e1
    have e2' : Audit.A2824s18.InA f x' y' := e2
    have hh := h X f hD' x y x' y' e1' e2'
    rcases hor with hc | hc | hc | hc
    · exact hh.1 hc
    · exact hh.2.1 hc
    · exact hh.2.2.1 hc
    · exact hh.2.2.2 hc

end Sub.S2824s18
