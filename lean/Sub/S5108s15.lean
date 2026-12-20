import Mathlib
import Audit.A5108
import Audit.A5108s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5108s15

open Audit.A5108 Audit.A5108s15

set_option maxHeartbeats 100000 in
theorem permutation_ones (n : ℕ) (a b : Fin n → Bool) :
    ((ones a).card = (ones b).card) ↔
      ∃ p : Equiv.Perm (Fin n), ∀ i, a i = b (p i) := by
  classical
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq (ones a) (ones b) h
    refine ⟨p,?_⟩
    intro i
    have he : a i = true ↔ b (p i) = true := by
      have hm : i ∈ ones a ↔ p i ∈ ones b := by
        rw [← hp]
        constructor
        · intro hi
          exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
        · intro hi
          obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp hi
          have heq : j=i := p.injective hji
          exact heq ▸ hj
      simpa only [ones,Finset.mem_filter,Finset.mem_univ,true_and] using hm
    cases h₁ : a i <;> cases h₂ : b (p i) <;> simp [h₁,h₂] at he ⊢
  · rintro ⟨p,hp⟩
    have he : (ones a).map p.toEmbedding = ones b := by
      ext j
      obtain ⟨i,rfl⟩ := p.surjective j
      constructor
      · intro hj
        obtain ⟨k,hk,hki⟩ := Finset.mem_map.mp hj
        have heq : k=i := p.injective hki
        subst k
        simpa only [ones,Finset.mem_filter,Finset.mem_univ,true_and,hp i] using hk
      · intro hj
        exact Finset.mem_map.mpr ⟨i,by simpa only [ones,Finset.mem_filter,Finset.mem_univ,true_and,hp i] using hj,rfl⟩
    rw [← he,Finset.card_map]

set_option maxHeartbeats 100000 in
theorem sorting_bridge (n : ℕ) (a b : Fin n → Bool) :
    sortedBits b a ↔ descendingPermutation n b a := by
  unfold sortedBits descendingPermutation
  rw [permutation_ones]

set_option maxHeartbeats 100000 in
theorem entry_bridge (n : ℕ) (b : Fin n → Bool) (i j : ℕ) :
    entry b i j ↔ tableEntry n b i j = true := by
  have he : firstBits b i = Finset.univ.filter (fun k : Fin n => k.val < i ∧ b k = true) := by
    ext k
    simp only [firstBits,ones,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]
  unfold entry tableEntry
  rw [he]
  by_cases h : j ≤ (Finset.univ.filter (fun k : Fin n => k.val < i ∧ b k = true)).card
  · rw [if_pos h]; simp only [h]
  · rw [if_neg h]; simp only [h,Bool.false_eq_true]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5108.claim_15 ↔ Audit.A5108s15.claim_1 := by
  unfold Audit.A5108.claim_15 Audit.A5108s15.claim_1
  constructor
  · intro h n b a hs i
    have he := h n b a ((sorting_bridge n a b).mpr hs) i
    rw [entry_bridge n b] at he
    cases h₁ : a i <;> cases h₂ : tableEntry n b (i.val+1) n <;> simp [h₁,h₂] at he ⊢
  · intro h n b a hs i
    have he := h n b a ((sorting_bridge n a b).mp hs) i
    rw [entry_bridge n b,he]

end Sub.S5108s15
