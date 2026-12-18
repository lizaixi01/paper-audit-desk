import Audit.A3591
import Audit.A3591s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3591s16

private theorem graph_agrees {V : Type} (A : Matrix V V ℝ) :
    Audit.A3591.rdGraph A ↔ Audit.A3591s16.signedGraph A := by
  constructor
  · intro h
    refine ⟨h.diag,h.sym,?_⟩
    intro x y
    by_cases hz : A x y = 0
    · exact Or.inl hz
    · exact Or.inr (h.sign x y hz)
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro x y hn
    exact Or.resolve_left (h.2.2 x y) hn

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3591.claim_16 ↔ Audit.A3591s16.claim_1 := by
  unfold Audit.A3591.claim_16 Audit.A3591s16.claim_1
  dsimp only
  constructor
  · intro h I _ _ _ V _ _ _ A ha
    obtain ⟨h1,h2⟩ := h I V A (fun i => (graph_agrees _).mpr (ha i))
    refine ⟨h1,?_⟩
    intro f hf
    obtain ⟨hs,hμ⟩ := h2 f hf
    refine ⟨hs,?_⟩
    intro first index hi hb
    obtain ⟨μ,hμ1,hμ2⟩ := hμ first index hi hb
    exact ⟨μ,hμ1,fun j w hw v hv => hμ2 w j hw v hv⟩
  · intro h I _ _ _ V _ _ _ A ha
    obtain ⟨h1,h2⟩ := h I V A (fun i => (graph_agrees _).mp (ha i))
    refine ⟨h1,?_⟩
    intro f hf
    obtain ⟨hs,hμ⟩ := h2 f hf
    refine ⟨hs,?_⟩
    intro first index hi hb
    obtain ⟨μ,hμ1,hμ2⟩ := hμ first index hi hb
    exact ⟨μ,hμ1,fun w j hw v hv => hμ2 j w hw v hv⟩

end Sub.S3591s16
