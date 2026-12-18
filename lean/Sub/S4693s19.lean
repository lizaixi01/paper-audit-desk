import Audit.A4693
import Audit.A4693s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4693s19

theorem oneDist_iff {L : Type} [CompleteLattice L] :
    Audit.A4693.oneDist L ↔ Audit.A4693s19.IsOneDistributive L := by
  unfold Audit.A4693.oneDist Audit.A4693s19.IsOneDistributive
  constructor
  · intro h c a b hab
    rw [hab, inf_top_eq]
    exact h a b hab c
  · intro h a b hab c
    have e := h c a b hab
    rw [hab, inf_top_eq] at e
    exact e

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4693.claim_19 ↔ Audit.A4693s19.claim_1 := by
  unfold Audit.A4693.claim_19 Audit.A4693s19.claim_1
  constructor
  · intro h L _ hat hd
    letI : IsAtomistic L := hat
    rcases subsingleton_or_nontrivial L with hs | hn
    · letI : Subsingleton L := hs
      exact fun _ _ _ => Subsingleton.elim _ _
    · letI : Nontrivial L := hn
      exact h L ((oneDist_iff (L := L)).mpr hd)
  · intro h L _ _ hat hd
    exact h L hat ((oneDist_iff (L := L)).mp hd)

end Sub.S4693s19
