import Mathlib
import Audit.A8707

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9262

open Audit.A8707

theorem prove_claim_5 : Audit.A8707.claim_5 := by
  intro lam hlam0 hlam1
  have hlam1' : lam ≤ 1 := hlam1.le

  have hthresh : ∀ B : ℕ, 1 ≤ B →
      lam * (B : ℝ) ≤ (B : ℝ) / lam ∧ (B : ℝ) < (B : ℝ) / lam := by
    intro B hB
    have hB0 : (0 : ℝ) < B := by exact_mod_cast lt_of_lt_of_le zero_lt_one hB
    constructor
    · rw [le_div_iff₀ hlam0]
      have h2 : lam * lam ≤ 1 := by nlinarith [hlam0, hlam1]
      nlinarith [mul_le_mul_of_nonneg_left h2 hB0.le]
    · rw [lt_div_iff₀ hlam0]
      nlinarith [hB0, hlam1, mul_pos hB0 (sub_pos.mpr hlam1)]
  refine ⟨?_, ?_, ?_⟩
  ·
    intro B y hB hy t ht
    have hB0 : (0 : ℝ) < B := by exact_mod_cast lt_of_lt_of_le zero_lt_one hB
    by_cases h : B ≤ y
    · have ht' : Nat.ceil (lam * (B : ℝ)) = t := by
        simpa [detSkiRentalAlg, h] using ht
      rw [← ht']
      exact Nat.ceil_pos.mpr (mul_pos hlam0 hB0)
    · have ht' : Nat.ceil ((B : ℝ) / lam) = t := by
        simpa [detSkiRentalAlg, h] using ht
      rw [← ht']
      exact Nat.ceil_pos.mpr (div_pos hB0 hlam0)
  ·
    intro B x y hB hx hy
    have hB0 : (0 : ℝ) < B := by exact_mod_cast lt_of_lt_of_le zero_lt_one hB
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hx0 : (0 : ℝ) ≤ x := by positivity
    obtain ⟨hlamB, -⟩ := hthresh B hB

    set t : ℕ := if B ≤ y then Nat.ceil (lam * (B : ℝ))
      else Nat.ceil ((B : ℝ) / lam) with ht
    have halg : detSkiRentalAlg lam B y = some t := by
      by_cases h : B ≤ y <;> simp [detSkiRentalAlg, h, ht]
    have htlo : lam * (B : ℝ) ≤ (t : ℝ) := by
      by_cases h : B ≤ y
      · rw [ht, if_pos h]
        exact Nat.le_ceil _
      · rw [ht, if_neg h]
        exact le_trans hlamB (Nat.le_ceil _)
    have hthi : (t : ℝ) < (B : ℝ) / lam + 1 := by
      by_cases h : B ≤ y
      · rw [ht, if_pos h]
        have h1 := Nat.ceil_lt_add_one (mul_nonneg hlam0.le hB0.le)
        linarith [h1, hlamB]
      · rw [ht, if_neg h]
        exact Nat.ceil_lt_add_one (div_nonneg hB0.le hlam0.le)
    have hγB : (1 + 1 / lam) * (B : ℝ) = (B : ℝ) + (B : ℝ) / lam := by
      field_simp
    have hγx : (1 + 1 / lam) * (x : ℝ) = (x : ℝ) + (x : ℝ) / lam := by
      field_simp
    have hγ1 : (1 : ℝ) ≤ 1 + 1 / lam := by
      have : (0 : ℝ) ≤ 1 / lam := by positivity
      linarith

    by_cases hxt : x < t
    · have hcost : detSkiCost B x (detSkiRentalAlg lam B y) = (x : ℝ) := by
        rw [halg]; simp [detSkiCost, hxt]
      have hxtR : (x : ℝ) < (t : ℝ) := by exact_mod_cast hxt
      have hboundB : (x : ℝ) ≤ (1 + 1 / lam) * (B : ℝ) := by
        rw [hγB]; linarith [hxtR, hthi, hB1]
      have hboundx : (x : ℝ) ≤ (1 + 1 / lam) * (x : ℝ) := by
        nlinarith [hγ1, hx0]
      rw [hcost, skiOpt]
      rcases le_total (B : ℝ) (x : ℝ) with h | h
      · rw [min_eq_left h]; exact hboundB
      · rw [min_eq_right h]; exact hboundx
    · have htx : t ≤ x := Nat.le_of_not_lt hxt
      have hcost : detSkiCost B x (detSkiRentalAlg lam B y)
          = (B : ℝ) + (t : ℝ) - 1 := by
        rw [halg]; simp [detSkiCost, hxt]
      have htxR : (t : ℝ) ≤ (x : ℝ) := by exact_mod_cast htx
      have hboundB : (B : ℝ) + (t : ℝ) - 1 ≤ (1 + 1 / lam) * (B : ℝ) := by
        rw [hγB]; linarith [hthi]
      have hxlam : (B : ℝ) ≤ (x : ℝ) / lam := by
        rw [le_div_iff₀ hlam0]
        have h : lam * (B : ℝ) ≤ (x : ℝ) := le_trans htlo htxR
        linarith [h]
      have hboundx : (B : ℝ) + (t : ℝ) - 1 ≤ (1 + 1 / lam) * (x : ℝ) := by
        rw [hγx]; linarith [htxR, hxlam]
      rw [hcost, skiOpt]
      rcases le_total (B : ℝ) (x : ℝ) with h | h
      · rw [min_eq_left h]; exact hboundB
      · rw [min_eq_right h]; exact hboundx
  ·
    intro B y hB hy
    have hB0 : (0 : ℝ) < B := by exact_mod_cast lt_of_lt_of_le zero_lt_one hB
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hy0 : (0 : ℝ) ≤ y := by positivity
    obtain ⟨-, hBlam⟩ := hthresh B hB
    by_cases h : B ≤ y
    ·
      set t : ℕ := Nat.ceil (lam * (B : ℝ)) with ht
      have halg : detSkiRentalAlg lam B y = some t := by
        simp [detSkiRentalAlg, h, ht]
      have hthi : (t : ℝ) < lam * (B : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hlam0.le hB0.le)
      have hmin : skiOpt B y = (B : ℝ) := by
        rw [skiOpt, min_eq_left]
        exact_mod_cast h
      rw [hmin]
      by_cases hyt : y < t
      · have hcost : detSkiCost B y (detSkiRentalAlg lam B y) = (y : ℝ) := by
          rw [halg]; simp [detSkiCost, hyt]
        have hytR : (y : ℝ) < (t : ℝ) := by exact_mod_cast hyt
        rw [hcost]
        nlinarith [hytR, hthi, hB1]
      · have hcost : detSkiCost B y (detSkiRentalAlg lam B y)
            = (B : ℝ) + (t : ℝ) - 1 := by
          rw [halg]; simp [detSkiCost, hyt]
        rw [hcost]
        nlinarith [hthi]
    ·

      set t : ℕ := Nat.ceil ((B : ℝ) / lam) with ht
      have halg : detSkiRentalAlg lam B y = some t := by
        simp [detSkiRentalAlg, h, ht]
      have htlo : (B : ℝ) / lam ≤ (t : ℝ) := Nat.le_ceil _
      have hyB : y < B := Nat.lt_of_not_le h
      have hyBR : (y : ℝ) < (B : ℝ) := by exact_mod_cast hyB
      have hmin : skiOpt B y = (y : ℝ) := by
        rw [skiOpt, min_eq_right hyBR.le]
      rw [hmin]
      by_cases hyt : y < t
      · have hcost : detSkiCost B y (detSkiRentalAlg lam B y) = (y : ℝ) := by
          rw [halg]; simp [detSkiCost, hyt]
        rw [hcost]
        nlinarith [hy0, hlam0.le]
      · exfalso
        have htyR : (t : ℝ) ≤ (y : ℝ) := by
          exact_mod_cast Nat.le_of_not_lt hyt
        linarith [htlo, hBlam, hyBR, htyR]

end Sub.S9262
