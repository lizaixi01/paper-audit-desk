import Audit.A4296
import Audit.A4296s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6572

open Audit.A4296 Audit.A4296s3

variable {X : Type} [Lattice X]

theorem partBridge (D : X → Prop) (e : X) (F : X → X → X) :
    OnPart D e F ↔ intervalLaws D e F := by
  constructor
  · intro p
    refine ⟨fun _ _ => p.closed, fun _ _ => p.comm, fun _ _ _ => p.assoc,
      ?_, fun _ => p.unit⟩
    intro x y z hx hy hz h
    refine ⟨p.mono hx hy hz h, ?_⟩
    rw [p.comm hz hx, p.comm hz hy]
    exact p.mono hx hy hz h
  · rintro ⟨c, m, a, h, u⟩
    exact ⟨fun {x y} => c x y, fun {x y} => m x y, fun {x y z} => a x y z,
      fun {x y z} hx hy hz le => (h x y z hx hy hz le).1, fun {x} => u x⟩

theorem opBridge (e : X) (U : X → X → X) : Uni e U ↔ unitalOp e U := by
  constructor
  · intro p
    exact ⟨p.comm, p.assoc, fun x y z h => ⟨p.mono x y z h, p.monoR x y z h⟩, p.unit⟩
  · rintro ⟨m, a, h, u⟩
    exact ⟨m, a, fun x y z le => (h x y z le).1, fun x y z le => (h x y z le).2, u⟩

variable [BoundedOrder X]

theorem insideBridge (e : X) : inside e ↔ e ≠ ⊥ ∧ e ≠ ⊤ :=
  and_congr bot_lt_iff_ne_bot lt_top_iff_ne_top

theorem rulesBridge (e : X) (F U : X → X → X) :
    printedTcases e F U ↔ rules e F U := by
  simp only [printedTcases, rules, strip, crossE, apart, off, or_assoc]

theorem solution : Audit.A4296.claim_3 ↔ Audit.A4296s3.claim_1 := by
  constructor
  · intro h L lat b e h₀ h₁ hc F hf
    have u := h L e F ((insideBridge e).mpr ⟨h₀, h₁⟩) hc ((partBridge _ e F).mpr hf)
    obtain ⟨U, hr, hu⟩ := u
    exact ⟨U, (rulesBridge e F U).mp hr, (opBridge e U).mp hu⟩
  · intro h L lat b e F he hc hf
    obtain ⟨h₀, h₁⟩ := (insideBridge e).mp he
    have u := h L e h₀ h₁ hc F ((partBridge _ e F).mp hf)
    obtain ⟨U, hr, hu⟩ := u
    exact ⟨U, (rulesBridge e F U).mpr hr, (opBridge e U).mpr hu⟩

end Sub.S6572
