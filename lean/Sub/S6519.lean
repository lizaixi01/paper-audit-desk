import Mathlib
import Audit.A1760

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6519

theorem solution : Audit.A1760.claim_1 := by
  intro k hk _ next _ hadj i j hij ⟨⟨ei, hei⟩, ⟨ej, hej⟩⟩
  classical
  have hL : ∀ a : Fin (k - 1), ∃ b : Fin k, next (Sum.inl a) = Sum.inr b := by
    intro a
    have h := hadj (Sum.inl a)
    cases hna : next (Sum.inl a) with
    | inl c => rw [hna] at h; exact False.elim h
    | inr b => exact ⟨b, rfl⟩
  let A : Finset (Audit.A1760.JoinVertex k) :=
    Finset.univ.map ⟨fun a : Fin (k - 1) => next (Sum.inl a),
      fun a b h => Sum.inl.inj (next.injective h)⟩
  let R : Finset (Audit.A1760.JoinVertex k) :=
    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hA_sub : A ⊆ R := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases hL a with ⟨b, hb⟩
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, hb.symm⟩
  have hi_not : next (Sum.inr i) ∉ A := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨a, _, ha⟩
    exact Sum.inl_ne_inr (next.injective ha)
  have hj_not : next (Sum.inr j) ∉ insert (next (Sum.inr i)) A := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨fun h => hij (Sum.inr.inj (next.injective h.symm)), fun hm => ?_⟩
    rcases Finset.mem_map.mp hm with ⟨a, _, ha⟩
    exact Sum.inl_ne_inr (next.injective ha)
  have hbig_sub : insert (next (Sum.inr j)) (insert (next (Sum.inr i)) A) ⊆ R := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hA
    · exact Finset.mem_map.mpr ⟨ej, Finset.mem_univ ej, hej.symm⟩
    · exact Finset.mem_map.mpr ⟨ei, Finset.mem_univ ei, hei.symm⟩
    · exact hA_sub hA
  have hle := Finset.card_le_card hbig_sub
  rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem hi_not] at hle
  have hA_card : A.card = k - 1 := by simp [A]
  have hR_card : R.card = k := by simp [R]
  rw [hA_card, hR_card] at hle
  omega

end Sub.S6519
