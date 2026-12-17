import Mathlib
import Audit.A5277
import Audit.A5277s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5813

theorem solution : Audit.A5277.claim_11 ↔ Audit.A5277s11.claim_1 := by
  constructor
  · intro h m n hm hn A b hA hb x hbox htot
    let P : Audit.A5277.DataA :=
      ⟨m, n, hm, hn, A, b, fun i j => ⟨(hA i j).1, (hA i j).2⟩, hb⟩
    have hsol : P.sol x := ⟨hbox, htot⟩
    obtain ⟨l, u, hmin, hmax, hle1, hle2⟩ := h P x hsol
    exact ⟨l, u, hmin.1.1, hmin.1.2,
      fun y hy hle => hmin.2 y ⟨hy.1, hy.2⟩ hle,
      hmax.1.1, hmax.1.2,
      fun y hy hle => hmax.2 y ⟨hy.1, hy.2⟩ hle,
      fun j => ⟨hle1 j, hle2 j⟩⟩
  · intro h P x hsol
    obtain ⟨xMin, xMax, hboxMin, htotMin, hminProp, hboxMax, htotMax, hmaxProp,
      hle⟩ := h P.m P.n P.hm P.hn P.a P.b
      (fun i j => ⟨(P.ha i j).1, (P.ha i j).2⟩) P.hb x hsol.1 hsol.2
    refine ⟨xMin, xMax, ⟨⟨hboxMin, htotMin⟩, fun y hy hle2 =>
      hminProp y ⟨hy.1, hy.2⟩ hle2⟩, ⟨⟨hboxMax, htotMax⟩, fun y hy hle2 =>
      hmaxProp y ⟨hy.1, hy.2⟩ hle2⟩, fun j => (hle j).1, fun j => (hle j).2⟩

end Sub.S5813
