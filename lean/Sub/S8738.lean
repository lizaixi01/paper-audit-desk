import Audit.A5556
import Audit.A5556s91

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8738

open Audit.A5556 Audit.A5556s91

theorem solution : Audit.A5556.claim_91 ↔ Audit.A5556s91.claim_1 := by
  constructor
  · intro h L lat bd m r bl s
    obtain ⟨a,c,u,d,v,p⟩ := bl
    obtain ⟨z,hz⟩ := h m r ⟨fun x => (c _ _).trans (u x),c,a,d,v,p⟩ s
    refine ⟨z,hz,?_⟩
    intro x
    have left : IsLUB ((fun y => m x y) '' s) (m x z) := by
      constructor
      · rintro _ ⟨y,hy,rfl⟩
        exact (d _ _ _).mpr ((hz.1 hy).trans ((d _ _ _).mp le_rfl))
      · intro b hb
        exact (d _ _ _).mpr (hz.2 (fun y hy => (d _ _ _).mp (hb ⟨y,hy,rfl⟩)))
    exact ⟨left, by rw [show (fun y => m y x) = m x from funext (fun y => c y x), c z x]; exact left⟩
  · intro LIFT V lat bd m r b s
    obtain ⟨x,hx,_⟩ := LIFT V m r
      ⟨b.assoc,b.com,fun x => (b.com _ _).trans (b.unit x),b.adj,b.divis,b.prelin⟩ s
    exact ⟨x,hx⟩

end Sub.S8738
