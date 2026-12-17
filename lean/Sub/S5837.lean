import Mathlib
import Audit.A5277
import Audit.A5277s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5837

theorem solution : Audit.A5277.claim_17 ↔ Audit.A5277s17.claim_1 := by
  constructor
  · intro h m n hm hn A b hA hb htot
    let P : Audit.A5277.DataA :=
      ⟨m, n, hm, hn, A, b, fun i j => ⟨(hA i j).1, (hA i j).2⟩, hb⟩
    have hsol1 : P.sol 1 := ⟨fun j => ⟨zero_le_one, le_rfl⟩, htot⟩
    obtain ⟨hmax1, hunique⟩ := h P hsol1
    refine ⟨⟨zero_le_one, le_rfl, htot, fun y hy hle =>
      hmax1.2 y ⟨hy.1, hy.2⟩ hle⟩, fun y hy =>
      hunique y ⟨⟨hy.1, hy.2.1⟩, fun z hz hle =>
        hy.2.2 z ⟨hz.1, hz.2⟩ hle⟩⟩
  · intro h P hsol1
    obtain ⟨hfirst, hunique⟩ := h P.m P.n P.hm P.hn P.a P.b
      (fun i j => ⟨(P.ha i j).1, (P.ha i j).2⟩) P.hb hsol1.2
    refine ⟨⟨hsol1, fun y hy hle => hfirst.2.2.2 y ⟨hy.1, hy.2⟩ hle⟩, fun x hx =>
      hunique x ⟨hx.1.1, hx.1.2, fun z hz hle =>
        hx.2 z ⟨hz.1, hz.2⟩ hle⟩⟩

end Sub.S5837
