import Audit.A4693
import Audit.A4693s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4693s47

open Set

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4693.claim_47 ↔ Audit.A4693s47.claim_1 := by
  unfold Audit.A4693.claim_47 Audit.A4693s47.claim_1
  constructor
  · intro h L _ hat hb
    letI : IsAtomistic L := hat
    rcases subsingleton_or_nontrivial L with hs | hn
    · letI : Subsingleton L := hs
      exfalso
      exact hb ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨x, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    · letI : Nontrivial L := hn
      obtain ⟨a,b,hab,c,hc,hna,hnb⟩ := h L hb
      refine ⟨a,b,hab,?_⟩
      intro eq
      have hm : c ∈ Audit.A4693s47.atomsOf L := hc
      rw [← eq] at hm
      exact hm.elim (fun ha => hna ha.2) (fun hb => hnb hb.2)
  · intro h L _ _ hat hb
    obtain ⟨a,b,hab,hn⟩ := h L hat hb
    have hs : Audit.A4693s47.atomsBelow a ∪ Audit.A4693s47.atomsBelow b ⊆ Audit.A4693s47.atomsOf L := by
      intro x hx
      exact hx.elim (fun ha => ha.1) (fun hb => hb.1)
    have ht : ¬ Audit.A4693s47.atomsOf L ⊆ Audit.A4693s47.atomsBelow a ∪ Audit.A4693s47.atomsBelow b :=
      fun hsub => hn (Subset.antisymm hs hsub)
    obtain ⟨c,hc,hnot⟩ := Set.not_subset.mp ht
    exact ⟨a,b,hab,c,hc,fun ha => hnot (Or.inl ⟨hc,ha⟩),fun hb => hnot (Or.inr ⟨hc,hb⟩)⟩

end Sub.S4693s47
