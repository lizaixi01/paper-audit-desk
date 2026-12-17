import Mathlib
import Audit.A2489
import Audit.A2489s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2489s5

universe u v

set_option maxHeartbeats 100000 in
private theorem transport_trinomial {K : Type u} {F : Type v} [Field K] [Field F]
    (e : K ≃+* F) (r s t : ℕ)
    (h : Function.Bijective (fun x : K => x^r + x^s + x^t)) :
    Function.Bijective (fun x : F => x^r + x^s + x^t) := by
  have transfer : ((e : K → F) ∘ ((fun x : K => x^r + x^s + x^t) ∘ (e.symm : F → K))) =
      (fun x : F => x^r + x^s + x^t) := by
    funext x
    change e (e.symm x ^ r + e.symm x ^ s + e.symm x ^ t) = _
    rw [map_add, map_add, map_pow, map_pow, map_pow, e.apply_symm_apply]
  rw [← transfer]
  exact e.bijective.comp (h.comp e.symm.bijective)

set_option maxHeartbeats 100000 in
private theorem characteristic_two (F : Type u) [Field F] [Fintype F] (m : ℕ)
    (cardinality : Fintype.card F = 2^m) : CharP F 2 := by
  have zero : (Fintype.card F : F) = 0 := Nat.cast_card_eq_zero F
  rw [cardinality, Nat.cast_pow] at zero
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (eq_zero_of_pow_eq_zero zero)

set_option maxHeartbeats 100000 in
private theorem from_small_field (F : Type u) [Field F] [Fintype F] (r s t : ℕ)
    (h : ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = Fintype.card F →
      Function.Bijective (fun x : K => x^r + x^s + x^t)) :
    Function.Bijective (fun x : F => x^r + x^s + x^t) := by
  let K := Fin (Fintype.card F)
  let e : K ≃ F := (Fintype.equivFin F).symm
  letI : Field K := e.field
  exact transport_trinomial e.ringEquiv r s t (h K (Fintype.card_fin _))

private theorem first_power {F : Type u} [Field F] (s t : ℕ) :
    (fun x : F => x ^ (1 : ℕ) + x^s + x^t) = (fun x : F => x + x^s + x^t) := by
  funext x
  rw [pow_one]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2489.claim_5 ↔ Audit.A2489s5.claim_1.{u} := by
  unfold Audit.A2489.claim_5 Audit.A2489s5.claim_1
  constructor
  · intro first m F _ _ _ evenM hm cardinality
    rw [← first_power]
    apply from_small_field
    intro K _ _ sameCard
    rw [first_power]
    exact first m evenM hm K (sameCard.trans cardinality)
  · intro second m evenM hm F _ _ cardinality
    let K := ULift.{u} F
    let e : K ≃+* F := ULift.ringEquiv
    have cardLift : Fintype.card K = 2^m :=
      (Fintype.card_congr e.toEquiv).trans cardinality
    letI : CharP K 2 := characteristic_two K m cardLift
    have h := second m K evenM hm cardLift
    rw [← first_power] at h ⊢
    exact transport_trinomial e _ _ _ h

end Sub.S2489s5
