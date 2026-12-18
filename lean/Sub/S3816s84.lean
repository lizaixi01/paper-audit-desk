import Audit.A3816
import Audit.A3816s84

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s84

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3816.claim_84 ↔ Audit.A3816s84.claim_1 := by
  unfold Audit.A3816.claim_84 Audit.A3816.hlPrintedSymmetricTrialRecoversAlpha Audit.A3816s84.claim_1
  constructor
  · intro h v E a hv hE hExists hMax
    have hGreatest : IsGreatest {r : ℕ | ∃ S : Finset (Fin v),
        Audit.A3816.hlNesterovStable E S ∧ S.card = r} a := by
      refine ⟨hExists,?_⟩
      rintro r ⟨S,hs,rfl⟩
      exact hMax S hs
    obtain ⟨⟨ha,hv',he⟩,hLe⟩ := h v E a hv hE hGreatest
    exact ⟨ha,hv',he,fun l hl hl' he' => hLe ⟨hl,hl',he'⟩⟩
  · intro h v E a hv hE hG
    have hBound : ∀ S : Finset (Fin v), Audit.A3816s84.stable E S → S.card ≤ a := by
      intro S hs
      exact hG.2 ⟨S,hs,rfl⟩
    obtain ⟨ha,hav,he,hLe⟩ := h v E a hv hE hG.1 hBound
    refine ⟨⟨ha,hav,he⟩,?_⟩
    rintro l ⟨hl,hlv,he'⟩
    exact hLe l hl hlv he'

end Sub.S3816s84
