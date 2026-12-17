import Mathlib
import Audit.A3770
import Audit.A3770s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s28

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3770.claim_28 ↔ Audit.A3770s28.claim_1 := by
  unfold Audit.A3770.claim_28 Audit.A3770s28.claim_1 Audit.A3770.exceptional
    Audit.A3770.cHigh Audit.A3770.vertexQuot Audit.A3770.blockAvg Audit.A3770s28.quotientAt
    Audit.A3770.qpoly Audit.A3770.hiLast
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

end Sub.S3770s28
