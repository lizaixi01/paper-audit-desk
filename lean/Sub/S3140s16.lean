import Audit.A3140
import Audit.A3140s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3140s16

private theorem split_agrees {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) :
    Audit.A3140.IsFullRankTypeI p m Q ↔ Audit.A3140s16.splitType (m:=m) Q := by
  constructor
  · rintro ⟨hm,⟨e⟩⟩
    exact ⟨hm,e.toLinearEquiv,e.map_app⟩
  · rintro ⟨hm,e,he⟩
    exact ⟨hm,⟨⟨e,he⟩⟩⟩

private theorem nonsplit_agrees {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) :
    Audit.A3140.IsFullRankTypeIII p m Q ↔ Audit.A3140s16.nonsplitType (m:=m) Q := by
  constructor
  · rintro ⟨hm,h₂,ζ,hζ,⟨e⟩⟩
    exact ⟨hm,h₂,ζ,hζ,e.toLinearEquiv,e.map_app⟩
  · rintro ⟨hm,h₂,ζ,hζ,e,he⟩
    exact ⟨hm,h₂,ζ,hζ,⟨⟨e,he⟩⟩⟩

private theorem sign_agrees {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) (ε : ℤ) :
    ((ε=1 ∧ Audit.A3140.IsFullRankTypeI p m Q) ∨
      (ε = -1 ∧ Audit.A3140.IsFullRankTypeIII p m Q)) ↔ Audit.A3140s16.correctSign (m:=m) Q ε := by
  rw [Audit.A3140s16.correctSign, split_agrees, nonsplit_agrees]

private theorem polynomial_agrees {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (c : Fin (m/2+1) → F) :
    ((∑ i : Fin (m/2+1), Audit.A3140.traceMonomialQuad (c i) i.val :
      QuadraticForm (ZMod p) F) : F → ZMod p) =
    fun x => ∑ i : Fin (m/2+1), Algebra.trace (ZMod p) F (c i*x^(p^i.val+1)) := by
  funext x
  rw [QuadraticMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => rfl)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3140.claim_16 ↔ Audit.A3140s16.claim_1 := by
  unfold Audit.A3140.claim_16 Audit.A3140s16.claim_1
  dsimp only
  constructor
  · intro first p m _ hp hm F _ _ _ hc c hb
    have hh := polynomial_agrees (p:=p) (m:=m) c
    rw [← hh] at hb ⊢
    have g := first p m hp hm F hc c hb
    refine ⟨g.1,?_⟩
    intro he ε hs
    exact g.2 he ε ((sign_agrees (m:=m) _ ε).mpr hs)
  · intro second p m _ hp hm F _ _ _ hc c hb
    have hh := polynomial_agrees (p:=p) (m:=m) c
    have hg := second p m hp hm F hc c
    rw [← hh] at hg
    have g := hg hb
    refine ⟨g.1,?_⟩
    intro he ε hs
    exact g.2 he ε ((sign_agrees (m:=m) _ ε).mp hs)

end Sub.S3140s16
