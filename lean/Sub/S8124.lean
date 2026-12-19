import Mathlib
import Audit.A1945

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8124

open Audit.A1945 Finset

theorem prove_claim_1 : Audit.A1945.claim_1 := by
  intro A M dis meets
  have hit (e : M) : ∃ v∈A, v∈e.val := by
    obtain ⟨v,edge,inside⟩ := meets e.val e.property
    exact ⟨v,inside,edge⟩
  choose f hf using hit
  let map := fun e : M => (⟨f e,(hf e).1⟩ : A)
  have inj : Function.Injective map := by
    intro x y h
    apply Subtype.ext
    by_contra ne
    have eq : f x=f y := congrArg Subtype.val h
    exact disjoint_left.mp (dis _ x.property _ y.property ne) (hf x).2 (eq.symm ▸ (hf y).2)
  simpa using Fintype.card_le_of_injective map inj

theorem prove_claim_2 : Audit.A1945.claim_2 := by
  norm_num [Audit.A1945.claim_2,predictedFraction]

set_option maxRecDepth 8192 in
theorem prove_claim_4 : Audit.A1945.claim_4 := by
  unfold claim_4
  decide

-- For arbitrary disjoint parts A, B this counts the three other
-- vertices of an edge through v. In B, exactly the triples entirely
-- in B minus v are missing. In A every possible triple is present.
theorem degreeFormula (A B : Finset ℕ) (dis : Disjoint A B)
    {v : ℕ} (hv : v∈A∪B) :
    let N := ((A∪B).erase v).powersetCard 3
    let yes := fun U : Finset ℕ => ¬ Disjoint (insert v U) A
    (N.filter yes).card =
      ((A∪B).card-1).choose 3 - (if v∈A then 0 else (B.card-1).choose 3) := by
  intro N yes
  have size : N.card=((A∪B).card-1).choose 3 := by rw [card_powersetCard,card_erase_of_mem hv]
  have identity := card_filter_add_card_filter_not (s:=N) yes
  rw [size] at identity
  by_cases h : v∈A
  · have empty : (N.filter fun U => ¬yes U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U hu
      exact (mem_filter.mp hu).2 (not_disjoint_iff.mpr ⟨v,mem_insert_self _ _,h⟩)
    rw [empty,card_empty] at identity
    rw [ite_eq_left h]
    omega
  · have mem := (mem_union.mp hv).resolve_left h
    have missing : (N.filter fun U => ¬yes U) = (B.erase v).powersetCard 3 := by
      ext U
      simp only [N,yes,mem_filter,not_not,mem_powersetCard]
      constructor
      · rintro ⟨⟨sub,card⟩,off⟩
        refine ⟨?_,card⟩
        intro x hx
        obtain ⟨ne,inU⟩ := mem_erase.mp (sub hx)
        exact mem_erase.mpr ⟨ne,(mem_union.mp inU).resolve_left
          (disjoint_left.mp off (mem_insert_of_mem hx))⟩
      · rintro ⟨sub,card⟩
        refine ⟨⟨?_,card⟩,?_⟩
        · intro x hx
          obtain ⟨ne,xb⟩ := mem_erase.mp (sub hx)
          exact mem_erase.mpr ⟨ne,mem_union_right _ xb⟩
        · rw [disjoint_insert_left]
          exact ⟨h,Disjoint.mono_left (sub.trans (erase_subset _ _)) dis.symm⟩
    rw [missing,card_powersetCard,card_erase_of_mem mem] at identity
    rw [ite_eq_right h]
    omega

end Sub.S8124
