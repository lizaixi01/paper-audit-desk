import Audit.A4693
import Audit.A4693s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4693s18

theorem oneDist_iff {L : Type} [CompleteLattice L] :
    Audit.A4693.oneDist L ↔ Audit.A4693s18.IsOneDistributive L := by
  unfold Audit.A4693.oneDist Audit.A4693s18.IsOneDistributive
  constructor
  · intro h c a b hab
    rw [hab, inf_top_eq]
    exact h a b hab c
  · intro h a b hab c
    have e := h c a b hab
    rw [hab, inf_top_eq] at e
    exact e

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4693.claim_18 ↔ Audit.A4693s18.claim_1 := by
  unfold Audit.A4693.claim_18 Audit.A4693s18.claim_1
  constructor
  · intro h L _ hat
    letI : IsAtomistic L := hat
    rcases subsingleton_or_nontrivial L with hs | hn
    · letI : Subsingleton L := hs
      constructor
      · intro _
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨x, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      · intro _ _ _ _ _
        exact Subsingleton.elim _ _
    · letI : Nontrivial L := hn
      exact (oneDist_iff (L := L)).symm.trans (h L)
  · intro h L _ _ hat
    exact (oneDist_iff (L := L)).trans (h L hat)

end Sub.S4693s18
