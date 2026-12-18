import Audit.A2924
import Audit.A2924s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s14

open scoped Classical

theorem sorted_pair {n : ℕ} (u v : Fin n) :
    Audit.A2924.grSort u v = (min u v,max u v) := by
  unfold Audit.A2924.grSort
  by_cases h : u < v
  · rw [if_pos h,min_eq_left h.le,max_eq_right h.le]
  · have h' := le_of_not_gt h
    rw [if_neg h,min_eq_right h',max_eq_left h']

theorem colour_count {n : ℕ} {C : Type} (c : Fin n × Fin n → C) (a : C) :
    Nat.card {e : Fin n × Fin n // e.1 < e.2 ∧ c e = a} =
      Audit.A2924s14.edgeColourCount c a := by
  unfold Audit.A2924s14.edgeColourCount
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2924.claim_14 ↔ Audit.A2924s14.claim_1 := by
  unfold Audit.A2924.claim_14 Audit.A2924s14.claim_1 Audit.A2924.grFew Audit.A2924.grPath
  constructor
  · intro h n hn C c hf
    obtain ⟨p,hp,a,ha⟩ := h n hn C c (fun b hb => by
      rw [colour_count c b]
      exact hf b hb)
    exact ⟨p,hp,a,fun i j hij => by rw [← sorted_pair (p i) (p j)]; exact ha i j hij⟩
  · intro h n hn C c hf
    obtain ⟨p,hp,a,ha⟩ := h n hn C c (fun b hb => by
      rw [← colour_count c b]
      exact hf b hb)
    exact ⟨p,hp,a,fun i j hij => by rw [sorted_pair (p i) (p j)]; exact ha i j hij⟩

end Sub.S2924s14
