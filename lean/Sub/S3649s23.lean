import Mathlib
import Audit.A3649
import Audit.A3649s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s23

open Finset SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3649.claim_23 ↔ Audit.A3649s23.claim_1 := by
  unfold Audit.A3649.claim_23 Audit.A3649s23.claim_1 Audit.A3649.subregular Audit.A3649.gapOne
    Audit.A3649.high Audit.A3649s23.highCount Audit.A3649.profile Audit.A3649s23.degreeCounts Audit.A3649.condition7
  dsimp only
  constructor
  · intro first V _ _ _ G _ hn hgap hcount hshape
    obtain ⟨hm,h₂,h₃,hineq⟩ := first V G hn hgap (fun h => hcount h.2)
      (fun h => hshape (Or.inl h)) (fun h => hshape (Or.inr h))
    exact ⟨hineq,hm,h₂,h₃⟩
  · intro second V _ _ _ G _ hn hgap hsub h₁ h₂
    obtain ⟨hineq,hm,h₂case,h₃case⟩ := second V G hn hgap
      (fun h => hsub ⟨hgap,h⟩) (fun h => Or.elim h h₁ h₂)
    exact ⟨hm,h₂case,h₃case,hineq⟩

end Sub.S3649s23
