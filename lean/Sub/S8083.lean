import Mathlib
import Audit.A1769

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8083

open Audit.A1769 Finset

-- An element can occur in the new overlap only when both of its
-- memberships have already been used up.
theorem chain {n : ℕ} (f : Finset (Fin n) → ℝ)
    (sm : ∀ A B, f (A∪B)+f (A∩B) ≤ f A+f B)
    (S : Finset (Fin n)) (parts : List (Finset (Fin n)))
    (meet : meetingOrder S parts)
    (cap : ∀ x, memberCount x (S::parts) ≤ 2) :
    let P := overlaps S parts
    P.length = parts.length ∧
    (∀ A∈P, Finset.Nonempty A) ∧ P.Pairwise Disjoint ∧
    (∀ x, (∃ A∈P, x∈A) ↔ memberCount x (S::parts)=2) ∧
    f (mergeParts S parts)+(P.map f).sum ≤ f S+(parts.map f).sum := by
  induction parts generalizing S with
  | nil =>
    simp [overlaps,mergeParts,memberCount]
    intro x;split <;> decide
  | cons B rest ih =>
    rw [meetingOrder] at meet
    have count (x : Fin n) : memberCount x (S::B::rest) =
        (if x∈S∩B then 1 else 0) + memberCount x ((S∪B)::rest) := by
      by_cases u : x∈S <;> by_cases v : x∈B <;>
        simp [memberCount,u,v] <;> omega
    have bound (x : Fin n) : memberCount x ((S∪B)::rest) ≤ 2 := by
      have := cap x
      rw [count] at this
      omega
    obtain ⟨len,inhab,pair,covers,cost⟩ := ih (S∪B) meet.2 bound
    simp only [overlaps,List.length_cons,len,List.mem_cons,List.pairwise_cons,
      mergeParts,List.map_cons,List.sum_cons,true_and]
    refine ⟨?_,⟨?_,pair⟩,?_,?_⟩
    · intro A ha
      rcases ha with rfl|h
      · exact meet.1
      · exact inhab _ h
    · intro A ha
      apply Finset.disjoint_left.mpr
      intro x hx ax
      have e := (covers x).mp ⟨A,ha,ax⟩
      have b := cap x
      rw [count,ite_eq_left hx,e] at b
      omega
    · intro x
      have c := cap x
      rw [count] at c ⊢
      by_cases h : x∈S∩B
      · have lower : 1 ≤ memberCount x ((S∪B)::rest) := by
          have u : x∈S∪B := mem_union_left _ (mem_inter.mp h).1
          rw [memberCount,ite_eq_left u]
          omega
        rw [ite_eq_left h] at c ⊢
        exact iff_of_true ⟨S∩B,Or.inl rfl,h⟩ (by omega)
      · rw [ite_eq_right h,zero_add,←covers]
        constructor
        · rintro ⟨A,rfl|ha,ax⟩
          · exact (h ax).elim
          · exact ⟨A,ha,ax⟩
        · rintro ⟨A,ha,ax⟩
          exact ⟨A,Or.inr ha,ax⟩
    · linarith [sm S B]

theorem prove_claim_1 : Audit.A1769.claim_1 := by
  intro n f S parts sm _ meet cap
  exact chain f sm S parts meet cap

end Sub.S8083
