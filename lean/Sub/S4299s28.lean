import Mathlib
import Audit.A4299
import Audit.A4299s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4299s28

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4299.claim_28 ↔ Audit.A4299s28.claim_1 := by
  unfold Audit.A4299.claim_28 Audit.A4299s28.claim_1 Audit.A4299.exceptional
    Audit.A4299.cHigh Audit.A4299.vertexQuot Audit.A4299.blockAvg Audit.A4299s28.quotientAt
    Audit.A4299.qpoly Audit.A4299.hiLast
  constructor
  · intro first V _ _ _ G _ hn u k hdegree hrest
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := first V G hn u k ⟨hdegree,hrest⟩
    have hB := h₁.trans h₂
    have hC := hB.trans h₃
    have hD := hC.trans h₄
    exact ⟨h₁,hB,hC,hD,hD.trans_le h₅,h₆⟩
  · intro second V _ _ _ G _ hn u k ⟨hdegree,hrest⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := second V G hn u k hdegree hrest
    exact ⟨h₁,h₁.symm.trans h₂,h₂.symm.trans h₃,h₃.symm.trans h₄,h₄.symm.trans_le h₅,h₆⟩

end Sub.S4299s28
