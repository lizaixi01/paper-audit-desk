import Mathlib
import Audit.A2498
import Audit.A2498s22

set_option autoImplicit false

namespace Sub.S2498s22

theorem solution : Audit.A2498.claim_22 ↔ Audit.A2498s22.claim_1 := by
  have hleft : ¬ Audit.A2498.claim_22 := Audit.A2498.refute_claim_22
  have hright : ¬ Audit.A2498s22.claim_1 := by
    intro h
    have hEq := h.2.2.2.2.2.2.2.2.1
    have hhw0 : ∀ c : Audit.A2498s22.Idx7 → ZMod 3, Audit.A2498s22.hw c = 0 → c = 0 := by
      intro c hc
      ext i
      show c i = 0
      by_contra hi
      have hpos : 0 < Audit.A2498s22.hw c := by
        unfold Audit.A2498s22.hw
        apply Finset.card_pos.mpr
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      omega
    have hle1 : Audit.A2498s22.numWeight7 0 ≤ 1 := by
      unfold Audit.A2498s22.numWeight7
      calc (Audit.A2498s22.codeFinset7.filter (fun c => Audit.A2498s22.hw c = 0)).card
          ≤ ({(0 : Audit.A2498s22.Idx7 → ZMod 3)} : Finset (Audit.A2498s22.Idx7 → ZMod 3)).card := by
            apply Finset.card_le_card
            intro c hc
            have hc0 : Audit.A2498s22.hw c = 0 := (Finset.mem_filter.mp hc).2
            have hceq : c = 0 := hhw0 c hc0
            exact Finset.mem_singleton.mpr hceq
        _ = 1 := Finset.card_singleton _
    have hcoeff : Audit.A2498s22.weightEnum7.coeff 0 = (Audit.A2498s22.numWeight7 0 : ℤ) := by
      unfold Audit.A2498s22.weightEnum7
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (0 : ℕ)]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro i _ hi0
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (fun hh => hi0 hh.symm), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (show 0 < 2187 by omega)) hnot
    have hnumle : (Audit.A2498s22.numWeight7 0 : ℤ) ≤ 1 := by exact_mod_cast hle1
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) hEq
    rw [hcoeff] at hc
    simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at hc
    have hz98 : (0 : ℤ) ^ 98 = 0 := zero_pow (by omega)
    have hz1458 : (0 : ℤ) ^ 1458 = 0 := zero_pow (by omega)
    have hz1466 : (0 : ℤ) ^ 1466 = 0 := zero_pow (by omega)
    have hz1472 : (0 : ℤ) ^ 1472 = 0 := zero_pow (by omega)
    have hz1487 : (0 : ℤ) ^ 1487 = 0 := zero_pow (by omega)
    have hz1517 : (0 : ℤ) ^ 1517 = 0 := zero_pow (by omega)
    simp only [hz98, hz1458, hz1466, hz1472, hz1487, hz1517, mul_zero, add_zero] at hc
    revert hc
    generalize hAeq : (1344 : ℤ) ^ 1451 = A
    generalize hBeq : (1120 : ℤ) ^ 1454 = B
    generalize hCeq : (896 : ℤ) ^ 1457 = C
    intro hc
    have hApos : 0 < A := by
      rw [← hAeq]
      positivity
    have hBpos : 0 < B := by
      rw [← hBeq]
      positivity
    have hCpos : 0 < C := by
      rw [← hCeq]
      positivity
    omega
  constructor
  · intro h
    exact absurd h hleft
  · intro h
    exact absurd h hright

end Sub.S2498s22
