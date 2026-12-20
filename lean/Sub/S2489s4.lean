import Mathlib
import Audit.A2489
import Audit.A2489s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2489s4

universe u v

set_option maxHeartbeats 100000 in
private theorem transfer2489 {K : Type u} {L : Type v} [Field K] [Field L]
    (e : K ≃+* L) (m : ℕ) (a b : K)
    (h : (∃ x : L, x^2 + e a * x + e b = 0) ↔
      (∑ i ∈ Finset.range m, (e b / (e a)^2)^(2^i)) = 0) :
    (∃ x : K, x^2 + a*x + b = 0) ↔
      (∑ i ∈ Finset.range m, (b/a^2)^(2^i)) = 0 := by
  have hl : (∃ x : K, x^2 + a*x + b = 0) ↔ (∃ x : L, x^2 + e a*x + e b = 0) := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨e x, by simpa only [map_add,map_mul,map_pow,map_zero] using congrArg e hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := e.surjective x
      refine ⟨y,e.injective ?_⟩
      simpa only [map_add,map_mul,map_pow,map_zero] using hx
  have he : e (∑ i ∈ Finset.range m, (b/a^2)^(2^i)) =
      ∑ i ∈ Finset.range m, (e b/(e a)^2)^(2^i) := by
    simp only [map_sum,map_pow,map_div₀]
  have hr : (∑ i ∈ Finset.range m, (e b/(e a)^2)^(2^i)) = 0 ↔
      (∑ i ∈ Finset.range m, (b/a^2)^(2^i)) = 0 := by
    rw [← he,← map_zero e]
    exact e.injective.eq_iff
  exact hl.trans (h.trans hr)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2489.claim_4 ↔ Audit.A2489s4.claim_1.{u} := by
  unfold Audit.A2489.claim_4 Audit.A2489s4.claim_1
  constructor
  · intro h m F _ _ _ hm hc a b
    by_cases ha : a = 0
    · subst a
      have ht : Audit.A2489s4.absTrace F m (b / (0:F)^2) = 0 := by
        unfold Audit.A2489s4.absTrace
        rw [zero_pow (by norm_num : (2:ℕ) ≠ 0), div_zero]
        exact Finset.sum_eq_zero (fun i _ => zero_pow (pow_ne_zero _ (by norm_num)))
      rw [ht]
      simp only [ne_eq,not_true_eq_false,false_implies,eq_self,iff_true]
    · rw [imp_iff_right ha]
      let e : F ≃+* Shrink.{0} F := (Shrink.ringEquiv.{0,u} F).symm
      have hc' : Fintype.card (Shrink.{0} F) = 2^m := (Fintype.card_congr e.toEquiv).symm.trans hc
      have ha' : e a ≠ 0 := fun hh => ha (e.injective (hh.trans (map_zero e).symm))
      unfold Audit.A2489s4.absTrace
      exact transfer2489.{u,0} e m a b (h m hm (Shrink.{0} F) hc' (e a) (e b) ha')
  · intro h m hm F _ _ hc a b ha
    let e : F ≃+* Shrink.{u} F := (Shrink.ringEquiv.{u,0} F).symm
    have hc' : Fintype.card (Shrink.{u} F) = 2^m := (Fintype.card_congr e.toEquiv).symm.trans hc
    have hmod : Fintype.card (Shrink.{u} F) % 2 = 0 := by
      rw [hc']
      exact Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (Nat.ne_of_gt hm))
    letI : CharP (Shrink.{u} F) 2 := (FiniteField.even_card_iff_char_two.mpr hmod) ▸ ringChar.charP _
    have ha' : e a ≠ 0 := fun hh => ha (e.injective (hh.trans (map_zero e).symm))
    have ht := h m (Shrink.{u} F) hm hc' (e a) (e b)
    rw [imp_iff_right ha'] at ht
    unfold Audit.A2489s4.absTrace at ht
    exact transfer2489.{0,u} e m a b ht

end Sub.S2489s4
