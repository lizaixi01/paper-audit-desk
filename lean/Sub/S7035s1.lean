import Mathlib
import Audit.A7035
import Audit.A7035s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7035s1

set_option maxHeartbeats 100000 in
theorem gap_free_bridge {V : Type} (G : SimpleGraph V) :
    Audit.A7035.IsGapFree G ↔ Audit.A7035s1.gapFree G := by
  unfold Audit.A7035.IsGapFree Audit.A7035s1.gapFree
  constructor
  · intro h a b c d hab hcd
    by_cases h₁ : a=c
    · subst c
      exact Or.inr (Or.inl hcd)
    by_cases h₂ : a=d
    · subst d
      exact Or.inl hcd.symm
    by_cases h₃ : b=c
    · subst c
      exact Or.inr (Or.inr (Or.inr hcd))
    by_cases h₄ : b=d
    · subst d
      exact Or.inr (Or.inr (Or.inl hcd.symm))
    obtain ⟨u,hu,v,hv,hadj⟩ := h hab hcd h₁ h₂ h₃ h₄
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact Or.inl hadj
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr (Or.inl hadj))
    · exact Or.inr (Or.inr (Or.inr hadj))
  · intro h a b c d hab hcd _ _ _ _
    rcases h a b c d hab hcd with h|h|h|h
    · exact ⟨a,Or.inl rfl,c,Or.inl rfl,h⟩
    · exact ⟨a,Or.inl rfl,d,Or.inr rfl,h⟩
    · exact ⟨b,Or.inr rfl,c,Or.inl rfl,h⟩
    · exact ⟨b,Or.inr rfl,d,Or.inr rfl,h⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7035.claim_1 ↔ Audit.A7035s1.claim_1 := by
  classical
  unfold Audit.A7035.claim_1 Audit.A7035s1.claim_1
  constructor
  · intro h V instF G x hg hd
    exact h V G x ((gap_free_bridge G).mpr hg) (by simpa only [SimpleGraph.ncard_neighborSet] using hd)
  · intro h V instF instD G instA x hg hd
    exact h V G x ((gap_free_bridge G).mp hg) (by simpa only [SimpleGraph.ncard_neighborSet] using hd)

end Sub.S7035s1
