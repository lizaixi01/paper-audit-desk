import Mathlib
import Audit.A8942

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9641

lemma aux631_pow_ratio_le {e : ℕ} (he : 1 ≤ e) :
    (((e : ℝ) + 2) / e) ^ e ≤ 9 := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  set q : ℝ := ((e : ℝ) + 2) / e with hq
  have hqpos : 0 < q := by positivity
  have hlog : Real.log q ≤ 2 / e := by
    have h := Real.log_le_sub_one_of_pos hqpos
    have hq1 : q - 1 = 2 / e := by
      rw [hq]
      field_simp
      ring
    linarith
  have hqe : q ^ e = Real.exp (e * Real.log q) := by
    calc q ^ e = (Real.exp (Real.log q)) ^ e := by rw [Real.exp_log hqpos]
      _ = Real.exp (e * Real.log q) := by rw [← Real.exp_nat_mul]
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  rw [hqe]
  refine le_trans (Real.exp_le_exp.mpr ?_) hexp2
  have : (e : ℝ) * Real.log q ≤ e * (2 / e) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt heR)
  have heq : (e : ℝ) * (2 / e) = 2 := by field_simp
  linarith

lemma aux631_gamma_bounds : ∀ d : ℕ, 1 ≤ d →
    (Real.sqrt (Real.pi * d) / 5) ^ d ≤ Real.Gamma ((d : ℝ) / 2 + 1) ∧
      Real.Gamma ((d : ℝ) / 2 + 1) ≤ (Real.sqrt (Real.pi * d) / 2) ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi315 : Real.pi < 3.15 := by have h := Real.pi_lt_d6; linarith
    have hpipos : (0 : ℝ) < Real.pi := Real.pi_pos
    rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
    · -- d = 1 : Gamma (3/2) = sqrt pi / 2
      have hG : Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
        have hcast : ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 := by norm_num
        rw [hcast, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        ring
      rw [hG]
      have hs : Real.sqrt (Real.pi * ((1 : ℕ) : ℝ)) = Real.sqrt Real.pi := by
        norm_num
      have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpipos
      constructor <;> simp only [pow_one, hs] <;> linarith
    · -- d = 2 : Gamma 2 = 1
      have hG : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
        have hcast : ((2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
        rw [hcast]
        have h := Real.Gamma_nat_eq_factorial 1
        simpa using h
      rw [hG]
      have hsq : (Real.sqrt (Real.pi * ((2 : ℕ) : ℝ))) ^ 2 = Real.pi * 2 := by
        rw [Real.sq_sqrt (by positivity)]
        norm_num
      constructor
      · rw [div_pow, hsq]
        norm_num
        linarith
      · rw [div_pow, hsq]
        norm_num
        linarith
    · obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e + 2 := ⟨d - 2, by omega⟩
      have he : 1 ≤ e := by omega
      obtain ⟨ihlo, ihhi⟩ := ih e (by omega) he
      have heR : (0 : ℝ) < e := by exact_mod_cast he
      have hcast : ((e + 2 : ℕ) : ℝ) = (e : ℝ) + 2 := by push_cast; ring
      have hG : Real.Gamma (((e + 2 : ℕ) : ℝ) / 2 + 1) =
          ((e : ℝ) / 2 + 1) * Real.Gamma ((e : ℝ) / 2 + 1) := by
        have harg : ((e + 2 : ℕ) : ℝ) / 2 + 1 = ((e : ℝ) / 2 + 1) + 1 := by
          rw [hcast]; ring
        rw [harg, Real.Gamma_add_one (by positivity)]
      rw [hG, hcast]
      have hcoef : (0 : ℝ) < (e : ℝ) / 2 + 1 := by positivity
      have hcoef' : (e : ℝ) / 2 + 1 = ((e : ℝ) + 2) / 2 := by ring
      constructor
      · -- lower bound
        have hsqrt_ratio : Real.sqrt (Real.pi * ((e : ℝ) + 2)) =
            Real.sqrt (Real.pi * e) * Real.sqrt (((e : ℝ) + 2) / e) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp
        have hpow_ratio : (Real.sqrt (((e : ℝ) + 2) / e)) ^ e ≤ 3 := by
          have hsq : ((Real.sqrt (((e : ℝ) + 2) / e)) ^ e) ^ 2 =
              (((e : ℝ) + 2) / e) ^ e := by
            rw [← pow_mul, mul_comm e 2, pow_mul,
              Real.sq_sqrt (by positivity)]
          have h9 := aux631_pow_ratio_le he
          by_contra hcon
          push_neg at hcon
          have hs2 : (9 : ℝ) < ((Real.sqrt (((e : ℝ) + 2) / e)) ^ e) ^ 2 := by
            nlinarith [mul_pos (sub_pos.mpr hcon)
              (show (0 : ℝ) < (Real.sqrt (((e : ℝ) + 2) / e)) ^ e + 3 by
                have : 0 ≤ (Real.sqrt (((e : ℝ) + 2) / e)) ^ e := by positivity
                linarith)]
          rw [hsq] at hs2
          linarith
        have hstep1 : (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 5) ^ (e + 2) =
            (Real.pi * ((e : ℝ) + 2) / 25) *
              (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 5) ^ e := by
          have hs2 : (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 5) ^ 2 =
              Real.pi * ((e : ℝ) + 2) / 25 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
            norm_num
          rw [pow_add, hs2]
          ring
        have hstep2 : (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 5) ^ e =
            (Real.sqrt (((e : ℝ) + 2) / e)) ^ e *
              (Real.sqrt (Real.pi * e) / 5) ^ e := by
          rw [hsqrt_ratio, mul_div_assoc, mul_pow, div_pow, div_pow]
          ring
        have hbase : (0 : ℝ) ≤ (Real.sqrt (Real.pi * e) / 5) ^ e := by positivity
        have hcoef_le : Real.pi * ((e : ℝ) + 2) / 25 * 3 ≤ (e : ℝ) / 2 + 1 := by
          rw [hcoef']
          have he2 : (0 : ℝ) < (e : ℝ) + 2 := by linarith
          nlinarith [hpi315, he2]
        calc (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 5) ^ (e + 2)
            = (Real.pi * ((e : ℝ) + 2) / 25) *
                ((Real.sqrt (((e : ℝ) + 2) / e)) ^ e *
                  (Real.sqrt (Real.pi * e) / 5) ^ e) := by
              rw [hstep1, hstep2]
          _ ≤ (Real.pi * ((e : ℝ) + 2) / 25 * 3) *
                (Real.sqrt (Real.pi * e) / 5) ^ e := by
              have h1 : (Real.sqrt (((e : ℝ) + 2) / e)) ^ e *
                    (Real.sqrt (Real.pi * e) / 5) ^ e ≤
                  3 * (Real.sqrt (Real.pi * e) / 5) ^ e :=
                mul_le_mul_of_nonneg_right hpow_ratio hbase
              have h2 : (0 : ℝ) ≤ Real.pi * ((e : ℝ) + 2) / 25 := by positivity
              calc (Real.pi * ((e : ℝ) + 2) / 25) *
                    ((Real.sqrt (((e : ℝ) + 2) / e)) ^ e *
                      (Real.sqrt (Real.pi * e) / 5) ^ e)
                  ≤ (Real.pi * ((e : ℝ) + 2) / 25) *
                      (3 * (Real.sqrt (Real.pi * e) / 5) ^ e) :=
                    mul_le_mul_of_nonneg_left h1 h2
                _ = (Real.pi * ((e : ℝ) + 2) / 25 * 3) *
                      (Real.sqrt (Real.pi * e) / 5) ^ e := by ring
          _ ≤ ((e : ℝ) / 2 + 1) * (Real.sqrt (Real.pi * e) / 5) ^ e :=
              mul_le_mul_of_nonneg_right hcoef_le hbase
          _ ≤ ((e : ℝ) / 2 + 1) * Real.Gamma ((e : ℝ) / 2 + 1) :=
              mul_le_mul_of_nonneg_left ihlo (le_of_lt hcoef)
      · -- upper bound
        have hstep1 : (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 2) ^ (e + 2) =
            (Real.pi * ((e : ℝ) + 2) / 4) *
              (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 2) ^ e := by
          have hs2 : (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 2) ^ 2 =
              Real.pi * ((e : ℝ) + 2) / 4 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
            norm_num
          rw [pow_add, hs2]
          ring
        have hmono : (Real.sqrt (Real.pi * e) / 2) ^ e ≤
            (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 2) ^ e := by
          apply pow_le_pow_left₀ (by positivity)
          have hsqrt : Real.sqrt (Real.pi * e) ≤
              Real.sqrt (Real.pi * ((e : ℝ) + 2)) := by
            apply Real.sqrt_le_sqrt
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hpipos)
            linarith
          linarith
        have hbase : (0 : ℝ) ≤ (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 2) ^ e := by
          positivity
        have hcoef_le : (e : ℝ) / 2 + 1 ≤ Real.pi * ((e : ℝ) + 2) / 4 := by
          rw [hcoef']
          have he2 : (0 : ℝ) < (e : ℝ) + 2 := by linarith
          nlinarith [hpi3, he2]
        calc ((e : ℝ) / 2 + 1) * Real.Gamma ((e : ℝ) / 2 + 1)
            ≤ ((e : ℝ) / 2 + 1) * (Real.sqrt (Real.pi * e) / 2) ^ e :=
              mul_le_mul_of_nonneg_left ihhi (le_of_lt hcoef)
          _ ≤ ((e : ℝ) / 2 + 1) *
                (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 2) ^ e :=
              mul_le_mul_of_nonneg_left hmono (le_of_lt hcoef)
          _ ≤ (Real.pi * ((e : ℝ) + 2) / 4) *
                (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 2) ^ e :=
              mul_le_mul_of_nonneg_right hcoef_le hbase
          _ = (Real.sqrt (Real.pi * ((e : ℝ) + 2)) / 2) ^ (e + 2) := by
              rw [hstep1]

theorem prove_claim_1 : Audit.A8942.claim_1 := by
  intro d hd
  obtain ⟨hlo, hhi⟩ := aux631_gamma_bounds d hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpipos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hGpos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hpow_inv : ∀ c : ℝ, 0 ≤ c →
      (c ^ d) ^ ((d : ℝ)⁻¹) = c := by
    intro c hc
    rw [← Real.rpow_natCast c d, ← Real.rpow_mul hc]
    rw [mul_inv_cancel₀ (ne_of_gt hdR), Real.rpow_one]
  have hroot_hi : (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹) ≤
      Real.sqrt (Real.pi * d) / 2 := by
    calc (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹)
        ≤ ((Real.sqrt (Real.pi * d) / 2) ^ d) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (le_of_lt hGpos) hhi (by positivity)
      _ = Real.sqrt (Real.pi * d) / 2 :=
          hpow_inv _ (by positivity)
  have hroot_lo : Real.sqrt (Real.pi * d) / 5 ≤
      (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹) := by
    calc Real.sqrt (Real.pi * d) / 5
        = ((Real.sqrt (Real.pi * d) / 5) ^ d) ^ ((d : ℝ)⁻¹) :=
          (hpow_inv _ (by positivity)).symm
      _ ≤ (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hlo (by positivity)
  have hsqrt1 : Real.sqrt (1 / Real.pi) = (Real.sqrt Real.pi)⁻¹ := by
    rw [one_div, Real.sqrt_inv]
  have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpipos)
  have hsqrt_d : Real.sqrt (Real.pi * d) / Real.sqrt Real.pi =
      Real.sqrt d := by
    rw [Real.sqrt_mul (le_of_lt hpipos)]
    field_simp
  constructor
  · show (1 / 5 : ℝ) * Real.sqrt d ≤
      Real.sqrt (1 / Real.pi) *
        (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹)
    rw [hsqrt1]
    have h1 : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (Real.pi * d) / 5) ≤
        (Real.sqrt Real.pi)⁻¹ *
          (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hroot_lo (by positivity)
    have h2 : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (Real.pi * d) / 5) =
        (1 / 5 : ℝ) * Real.sqrt d := by
      rw [← hsqrt_d]
      field_simp
    linarith
  · show Real.sqrt (1 / Real.pi) *
        (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹) ≤
      (1 / 2 : ℝ) * Real.sqrt d
    rw [hsqrt1]
    have h1 : (Real.sqrt Real.pi)⁻¹ *
          (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹) ≤
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (Real.pi * d) / 2) :=
      mul_le_mul_of_nonneg_left hroot_hi (by positivity)
    have h2 : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (Real.pi * d) / 2) =
        (1 / 2 : ℝ) * Real.sqrt d := by
      rw [← hsqrt_d]
      field_simp
    linarith

end Sub.S9641
