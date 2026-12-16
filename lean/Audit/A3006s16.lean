import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s16

def completeBipartiteGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj x y := (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
  symm := ⟨by rintro _ _ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]⟩
  loopless := ⟨by rintro (x | x) h <;> simp at h⟩

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ,
    (completeBipartiteGraph (Nat.ceil ((n : ℝ) / 2)) (Nat.floor ((n : ℝ) / 2))).edgeSet.ncard =
      Nat.floor (((n : ℝ) ^ 2) / 4)

end Audit.A3006s16
