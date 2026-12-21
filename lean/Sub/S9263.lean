import Mathlib
import Audit.A8707

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9263

open Audit.A8707

theorem prove_claim_1 : Audit.A8707.claim_1 := by
  intro lam hlam0 hlam1 alg hvalid hcons γ hrobust
  by_cases hcase : 1 ≤ (γ - 1) * lam
  · have h : 1 / lam ≤ γ - 1 := by
      rw [div_le_iff₀ hlam0]
      linarith [hcase]
    linarith [h]
  · exfalso
    push Not at hcase
    set d : ℝ := 1 - (γ - 1) * lam with hd
    have hd0 : 0 < d := by rw [hd]; linarith [hcase]
    obtain ⟨B, hB⟩ := exists_nat_gt (max 2 (γ / d))
    have hB2 : (2 : ℝ) < (B : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hB
    have hBγ : γ / d < (B : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hB
    have hB0 : (0 : ℝ) < (B : ℝ) := by linarith [hB2]
    have hBnat : 1 ≤ B := by
      have h : 1 < B := by exact_mod_cast (by linarith [hB2] : (1 : ℝ) < B)
      omega
    obtain ⟨y, hy⟩ := exists_nat_gt ((1 + lam) * (B : ℝ))
    have hy2 : (2 : ℝ) < (y : ℝ) := by
      have h1 : (2 : ℝ) < (1 + lam) * (B : ℝ) := by
        nlinarith [hB2, hlam0, hB0]
      linarith [hy, h1]
    have hynat : 1 ≤ y := by
      have h : 1 < y := by exact_mod_cast (by linarith [hy2] : (1 : ℝ) < y)
      omega
    have hBy : (B : ℝ) ≤ (y : ℝ) := by
      have h1 : (B : ℝ) ≤ (1 + lam) * (B : ℝ) := by
        nlinarith [mul_pos hlam0 hB0]
      linarith [hy, h1]
    have hconsBy := hcons B y hBnat hynat
    have hmin : skiOpt B y = (B : ℝ) := by
      rw [skiOpt, min_eq_left hBy]
    rw [hmin] at hconsBy
    cases halg : alg B y with
    | none =>
      rw [halg] at hconsBy
      simp only [detSkiCost] at hconsBy
      linarith [hy, hconsBy]
    | some t =>
      have ht1 : 1 ≤ t := hvalid B y hBnat hynat t halg
      have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      by_cases hyt : y < t
      · rw [halg] at hconsBy
        simp only [detSkiCost, hyt, if_true] at hconsBy
        linarith [hy, hconsBy]
      · rw [halg] at hconsBy
        simp only [detSkiCost, hyt, if_false] at hconsBy
        have hexp : (1 + lam) * (B : ℝ) = (B : ℝ) + lam * (B : ℝ) := by ring
        rw [hexp] at hconsBy
        have htbound : (t : ℝ) ≤ lam * (B : ℝ) + 1 := by linarith [hconsBy]
        have hrob := hrobust B t y hBnat ht1 hynat
        have hcost : detSkiCost B t (alg B y) = (B : ℝ) + (t : ℝ) - 1 := by
          rw [halg]; simp [detSkiCost]
        rw [hcost] at hrob
        have hminpos : (0 : ℝ) < skiOpt B t := by
          rw [skiOpt]
          exact lt_min hB0 (by linarith [ht1R])
        have hLHS : (0 : ℝ) < (B : ℝ) + (t : ℝ) - 1 := by
          linarith [hB2, ht1R]
        have hγ0 : (0 : ℝ) < γ :=
          (mul_pos_iff_of_pos_right hminpos).mp (lt_of_lt_of_le hLHS hrob)
        have hγt : γ * skiOpt B t ≤ γ * (t : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hγ0.le
          rw [skiOpt]
          exact min_le_right _ _
        have hkey : (B : ℝ) + (t : ℝ) - 1 ≤ γ * (t : ℝ) :=
          le_trans hrob hγt
        have hγ1 : (1 : ℝ) < γ := by
          by_contra hc
          push Not at hc
          have hle : γ * (t : ℝ) ≤ 1 * (t : ℝ) :=
            mul_le_mul_of_nonneg_right hc (by linarith [ht1R])
          linarith [hkey, hle, hB2]
        have hmul : (γ - 1) * (t : ℝ) ≤ (γ - 1) * (lam * (B : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left htbound (sub_nonneg.mpr hγ1.le)
        have hexp2 : γ * (t : ℝ) = (t : ℝ) + (γ - 1) * (t : ℝ) := by ring
        rw [hexp2] at hkey
        have hexp3 : (γ - 1) * (lam * (B : ℝ) + 1)
            = (γ - 1) * lam * (B : ℝ) + (γ - 1) := by ring
        rw [hexp3] at hmul
        have hexp4 : (B : ℝ) * d = (B : ℝ) - (γ - 1) * lam * (B : ℝ) := by
          rw [hd]; ring
        have hBd : (B : ℝ) * d ≤ γ := by
          rw [hexp4]
          linarith [hkey, hmul]
        have hcontra : γ < (B : ℝ) * d := (div_lt_iff₀ hd0).mp hBγ
        linarith [hBd, hcontra]

end Sub.S9263
