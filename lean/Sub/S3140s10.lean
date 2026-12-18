import Audit.A3140
import Audit.A3140s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3140s10

private theorem split_agrees {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) :
    Audit.A3140.IsFullRankTypeI p m Q ↔ Audit.A3140s10.splitType (m:=m) Q := by
  constructor
  · rintro ⟨hm,⟨e⟩⟩
    exact ⟨hm,e.toLinearEquiv,e.map_app⟩
  · rintro ⟨hm,e,he⟩
    exact ⟨hm,⟨⟨e,he⟩⟩⟩

private theorem nonsplit_agrees {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) :
    Audit.A3140.IsFullRankTypeIII p m Q ↔ Audit.A3140s10.nonsplitType (m:=m) Q := by
  constructor
  · rintro ⟨hm,h₂,ζ,hζ,⟨e⟩⟩
    exact ⟨hm,h₂,ζ,hζ,e.toLinearEquiv,e.map_app⟩
  · rintro ⟨hm,h₂,ζ,hζ,e,he⟩
    exact ⟨hm,h₂,ζ,hζ,⟨⟨e,he⟩⟩⟩

private theorem sign_agrees {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) (ε : ℤ) :
    ((ε=1 ∧ Audit.A3140.IsFullRankTypeI p m Q) ∨
      (ε = -1 ∧ Audit.A3140.IsFullRankTypeIII p m Q)) ↔ Audit.A3140s10.correctSign (m:=m) Q ε := by
  rw [Audit.A3140s10.correctSign, split_agrees, nonsplit_agrees]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3140.claim_10 ↔ Audit.A3140s10.claim_1 := by
  unfold Audit.A3140.claim_10 Audit.A3140s10.claim_1
  dsimp only
  constructor
  · intro h p m _ hp hm F _ _ _ hc α j t ha hj₁ hj₂ ht hd
    have g := h p m hp hm F hc α ha t j ht hj₁ hj₂ hd
    refine ⟨g.1,?_⟩
    intro he ε hs
    exact g.2 he ε ((sign_agrees (m:=m) (Audit.A3140.traceMonomialQuad (α^t) j) ε).mpr hs)
  · intro h p m _ hp hm F _ _ _ hc α ha t j ht hj₁ hj₂ hd
    have g := h p m hp hm F hc α j t ha hj₁ hj₂ ht hd
    refine ⟨g.1,?_⟩
    intro he ε hs
    exact g.2 he ε ((sign_agrees (m:=m) (Audit.A3140.traceMonomialQuad (α^t) j) ε).mp hs)

end Sub.S3140s10
