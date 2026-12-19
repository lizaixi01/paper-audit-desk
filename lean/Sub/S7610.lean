import Mathlib
import Audit.A6873

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7610

open Audit.A6873

theorem refute_claim_1 : ¬ Audit.A6873.claim_1 := by
  intro h
  have hmain := h 2 2 (1 : ZMod (3^2)) (by norm_num)
  have hval : IsGreatest (valuationSet 2 4 2) 2 := by
    constructor
    · unfold valuationSet valuationCondition
      decide
    · intro t ht
      unfold valuationSet valuationCondition at ht
      have hm : ((intLogistic 2)^[2] (4:ℤ)) = 3280 := by norm_num [intLogistic, Function.iterate_succ_apply]
      rw [hm] at ht
      have hdvd : ((3:ℤ)^t) ∣ 3276 := by
        have hh := ht
        change ((3280 : ℤ) : ZMod (3^t)) = ((4 : ℤ) : ZMod (3^t)) at hh
        rw [ZMod.intCast_eq_intCast_iff] at hh
        have h1 : ((3^t : ℕ) : ℤ) ∣ (4 - 3280) := Int.modEq_iff_dvd.mp hh
        have h2 : ((3^t : ℕ) : ℤ) ∣ (3280 - 4) := by
          have hneg : (4 - 3280 : ℤ) = -(3280 - 4) := by ring
          rw [hneg] at h1
          exact dvd_neg.mp h1
        have h4 : (3280 - 4 : ℤ) = 3276 := by norm_num
        rw [h4] at h2
        simpa [Nat.cast_pow] using h2
      by_contra hle
      push_neg at hle
      have h27 : (27:ℤ) ∣ (3:ℤ)^t := by
        have h3 : (3:ℤ)^3 ∣ (3:ℤ)^t := pow_dvd_pow 3 (by omega)
        simpa using h3
      have h27' : (27:ℤ) ∣ 3276 := dvd_trans h27 hdvd
      norm_num at h27'
  have hval' : IsGreatest (valuationSet 2 (orbitInt 2 (1 : ZMod (3^2)) (transientIndex (1 : ZMod (3^2)))) (2 % 3)) 2 := by
    have hi : transientIndex (1 : ZMod (3^2)) = 2 := by decide
    have hx : orbitInt 2 (1 : ZMod (3^2)) 2 = 4 := by decide
    rw [hi, hx]
    simpa using hval
  have hconcl := hmain 2 hval'
  have heq := hconcl.1 (by norm_num : 2 ≥ 2)
  have hper : sequencePeriod 2 (1 : ZMod (3^2)) = 1 := by
    classical
    have hfix : ∀ j : ℕ, (ringLogistic 2)^[j] (4 : ZMod (3^2)) = 4 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        rw [ih]
        decide
    have hseq : ∀ j : ℕ, 1 ≤ j → sequenceOrbit 2 (1 : ZMod (3^2)) j = 4 := by
      intro j hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      unfold sequenceOrbit
      rw [Function.iterate_succ_apply]
      have h1 : ringLogistic 2 (1 : ZMod (3^2)) = 4 := by decide
      rw [h1]
      exact hfix j'
    have hp1 : UltimatelyPeriodic 2 (1 : ZMod (3^2)) 1 := by
      constructor
      · norm_num
      · refine ⟨1, ?_⟩
        intro k
        rw [hseq (k+1+1) (by omega), hseq (k+1) (by omega)]
    have hex : ∃ L, UltimatelyPeriodic 2 (1 : ZMod (3^2)) L := ⟨1, hp1⟩
    have hfind : sequencePeriod 2 (1 : ZMod (3^2)) = Nat.find hex := by
      unfold sequencePeriod
      exact dif_pos hex
    rw [hfind]
    apply le_antisymm
    · exact Nat.find_min' hex hp1
    · exact Nat.succ_le_of_lt (Nat.find_spec hex).1
  rw [hper] at heq
  norm_num at heq

end Sub.S7610
