import Mathlib
import Audit.A4062
import Audit.A4062s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4062s4

private theorem same_filter {K : Type} {P Q : K → Prop} [DecidablePred P] [DecidablePred Q]
    (s : Finset K) (h : ∀ x, P x ↔ Q x) : s.filter P = s.filter Q := by
  apply Finset.ext
  intro x
  rw [Finset.mem_filter, Finset.mem_filter, h x]

set_option maxHeartbeats 100000 in
private theorem same_character {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) :
    Audit.A4062.eta x = Audit.A4062s4.quadChar x := by
  unfold Audit.A4062.eta Audit.A4062s4.quadChar IsSquare
  by_cases hz : x = 0
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz]
    by_cases hs : ∃ y : K, x = y * y
    · rw [if_pos hs, if_pos hs]
    · rw [if_neg hs, if_neg hs]

set_option maxHeartbeats 100000 in
private theorem same_spectrum {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (c : K) (d i : ℕ) : Audit.A4062.cOmega c d i = Audit.A4062s4.cOmega d c i := by
  unfold Audit.A4062.cOmega Audit.A4062s4.cOmega Audit.A4062s4.cDelta
  apply congrArg Finset.card
  apply same_filter
  intro b
  apply Iff.of_eq
  apply congrArg (fun a : ℕ => a = i)
  apply congrArg Finset.card
  let P := fun x : K => (x + 1)^d - c*x^d = b
  exact @same_filter K P P (fun x => inferInstanceAs (Decidable ((x + 1)^d - c*x^d = b)))
    (fun x => Classical.propDecidable (P x)) Finset.univ (fun _ => Iff.rfl)

set_option maxHeartbeats 100000 in
private theorem same_trace {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) :
    Audit.A4062.aTrace c = Audit.A4062s4.aTrace c := by
  unfold Audit.A4062.aTrace Audit.A4062s4.aTrace Audit.A4062s4.ellCard
  rw [Nat.cast_add, Nat.cast_one, add_comm 1]
  apply congrArg (fun a : Finset (K × K) => (a.card : ℤ) + 1 - (Fintype.card K + 1))
  let P := fun t : K × K => t.2^2 = t.1 * (t.1 - 1) * (t.1 - c^2)
  exact @same_filter (K × K) P P
    (fun t => inferInstanceAs (Decidable (t.2^2 = t.1 * (t.1 - 1) * (t.1 - c^2))))
    (fun t => Classical.propDecidable (P t)) Finset.univ (fun _ => Iff.rfl)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4062.claim_4 ↔ Audit.A4062s4.claim_1 := by
  unfold Audit.A4062.claim_4 Audit.A4062s4.claim_1
  constructor
  · intro h p n hp hp2 hn K _ _ hcard c hc hcone hcneg hs ht
    letI : DecidableEq K := Classical.decEq K
    have hold := h p n K hp (hp.eq_two_or_odd'.resolve_left hp2) hn hcard c hc hcone hcneg
      ((same_character (-1 : K)).trans hs) ((same_character (1 - c^2)).trans ht)
    rw [same_spectrum c _ 0, same_spectrum c _ 1, same_spectrum c _ 2, same_trace c] at hold
    exact hold
  · intro h p n K _ _ _ hp hodd hn hcard c hc hcone hcneg hs ht
    have hp2 : p ≠ 2 := by
      intro he
      have hone : p % 2 = 1 := Nat.odd_iff.mp hodd
      have hzero : p % 2 = 0 := (congrArg (fun x : ℕ => x % 2) he).trans rfl
      exact Nat.zero_ne_one (hzero.symm.trans hone)
    have hnew := h p n hp hp2 hn K hcard c hc hcone hcneg
      ((same_character (-1 : K)).symm.trans hs) ((same_character (1 - c^2)).symm.trans ht)
    rw [same_spectrum c _ 0, same_spectrum c _ 1, same_spectrum c _ 2, same_trace c]
    exact hnew

end Sub.S4062s4
