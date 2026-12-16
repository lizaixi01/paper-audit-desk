import Audit.A4368
import Audit.A4368s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5496

open Audit.A4368 Audit.A4368s15 Finset
open scoped Classical

def fullCross {V : Type} (f : V → Bool) : Bigraph V where
  side := f
  adj x y := f x ≠ f y
  symm _ _ h := h.symm
  cross _ _ h := h

theorem allValid {V : Type} (f : V → Bool) (B : Finset V) : Bip (fullCross f) 1 B := by
  intro x _
  have he : anti (fullCross f) B x = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y _ h
    exact h.2 h.1
  rw [he,card_empty]
  exact Nat.zero_le _

theorem rootNode {V : Type} [Fintype V] (f : V → Bool) (D : Finset V) :
    Node (fullCross f) 1 ∅ D (univ \ D) := by
  refine ⟨allValid _ _,by simp,by simp,disjoint_sdiff_self_right,?_⟩
  intro u
  simp [allValid]

theorem solution : Audit.A4368.claim_15 ↔ Audit.A4368s15.claim_1 := by
  constructor
  · rintro t V _ g s _ P C X l r _ h ⟨B,sub,_,m,n⟩
    exact t V g.side (fun _ _ => false) l r P C B sub.1 sub.2 h ⟨m,n⟩
  · intro t V _ d f _ l r P C B _ sub h pair
    have de : d = Classical.typeDecidableEq _ := Subsingleton.elim _ _
    subst d
    have q := t (fullCross f) 1 (by decide) _ _ _ l r (rootNode f (P ∪ C))
    rw [empty_union] at q
    exact q h ⟨B,⟨empty_subset _,by rw [empty_union]; exact sub⟩, allValid f B,pair⟩

end Sub.S5496
