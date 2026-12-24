import Mathlib
import Audit.A7508

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9675

theorem prove_claim_5 : Audit.A7508.claim_5 := by
  intro ε hε _
  set δ : ℝ := Real.log (1 + ε) - 1 + 1 / (1 + ε) with hδ
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hδpos : 0 < δ := by
    have hlog : Real.log (1 / (1 + ε)) < 1 / (1 + ε) - 1 := by
      apply Real.log_lt_sub_one_of_pos
      · positivity
      · intro hcon
        have : (1 : ℝ) = 1 + ε := by
          field_simp at hcon
          linarith
        linarith
    rw [Real.log_div one_ne_zero (ne_of_gt h1ε), Real.log_one] at hlog
    rw [hδ]
    have hfrac : ε / (1 + ε) = 1 - 1 / (1 + ε) := by field_simp; ring
    linarith
  refine ⟨δ / (2 * ε ^ 2), by positivity, ?_⟩
  intro K hK m hm α hα hα1
  have hK1 : (1 : ℝ) < K := by linarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set t : ℝ := K * m * α with ht
  have htpos : 0 < t := by positivity
  -- Chernoff / mgf bound
  have hbound : Audit.A7508.binProb m α K ≤
      Real.exp (-(m * α) * (K * Real.log K - K + 1)) := by
    have hsum : Audit.A7508.binProb m α K ≤ (K ^ t)⁻¹ * (1 - α + α * K) ^ m := by
      unfold Audit.A7508.binProb
      have hterm : ∀ k ∈ Finset.range (m + 1),
          (if t ≤ (k : ℝ) then (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k) else 0) ≤
            (K ^ t)⁻¹ * ((α * K) ^ k * (1 - α) ^ (m - k) * (m.choose k : ℝ)) := by
        intro k _
        have hp_nonneg : (0 : ℝ) ≤ (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k) := by
          positivity
        have hrhs_nonneg : (0 : ℝ) ≤
            (K ^ t)⁻¹ * ((α * K) ^ k * (1 - α) ^ (m - k) * (m.choose k : ℝ)) := by
          positivity
        by_cases hk : t ≤ (k : ℝ)
        · rw [if_pos hk]
          have hKk : K ^ t ≤ K ^ k := by
            have h1 : K ^ t ≤ K ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (le_of_lt hK1) hk
            rwa [Real.rpow_natCast] at h1
          have hKkpos : (0 : ℝ) < K ^ k := by positivity
          have hKtpos : (0 : ℝ) < K ^ t := Real.rpow_pos_of_pos hKpos t
          have heq : (α * K) ^ k * (1 - α) ^ (m - k) * (m.choose k : ℝ) =
              ((m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k)) * K ^ k := by ring
          rw [heq]
          have hfrac : (1 : ℝ) ≤ (K ^ t)⁻¹ * K ^ k := by
            rw [le_inv_mul_iff₀ hKtpos]
            simpa using hKk
          calc (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k)
              = ((m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k)) * 1 := by ring
            _ ≤ ((m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k)) *
                  ((K ^ t)⁻¹ * K ^ k) :=
                mul_le_mul_of_nonneg_left hfrac hp_nonneg
            _ = (K ^ t)⁻¹ * (((m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k)) * K ^ k) := by
                ring
        · rw [if_neg hk]
          exact hrhs_nonneg
      calc (∑ k ∈ Finset.range (m + 1),
              if t ≤ (k : ℝ) then (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k) else 0)
          ≤ ∑ k ∈ Finset.range (m + 1),
              (K ^ t)⁻¹ * ((α * K) ^ k * (1 - α) ^ (m - k) * (m.choose k : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (K ^ t)⁻¹ * (1 - α + α * K) ^ m := by
            rw [← Finset.mul_sum]
            congr 1
            rw [add_comm (1 - α) (α * K), add_pow]
    have hbase : (1 - α + α * K) ^ m ≤ Real.exp (m * α * (K - 1)) := by
      have h1 : 1 - α + α * K ≤ Real.exp (α * (K - 1)) := by
        have h := Real.add_one_le_exp (α * (K - 1))
        linarith
      have h2 : (0 : ℝ) ≤ 1 - α + α * K := by
        have : (0 : ℝ) ≤ α * (K - 1) := by positivity
        linarith
      calc (1 - α + α * K) ^ m ≤ (Real.exp (α * (K - 1))) ^ m :=
            pow_le_pow_left₀ h2 h1 m
        _ = Real.exp (m * α * (K - 1)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    have hKt : (K ^ t)⁻¹ = Real.exp (-(t * Real.log K)) := by
      rw [Real.rpow_def_of_pos hKpos, ← Real.exp_neg]
      congr 1
      ring
    calc Audit.A7508.binProb m α K
        ≤ (K ^ t)⁻¹ * (1 - α + α * K) ^ m := hsum
      _ ≤ Real.exp (-(t * Real.log K)) * Real.exp (m * α * (K - 1)) := by
          rw [hKt]
          exact mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
      _ = Real.exp (-(m * α) * (K * Real.log K - K + 1)) := by
          rw [← Real.exp_add]
          congr 1
          rw [ht]
          ring
  have hfirst : Audit.A7508.binProb m α K <
      (Real.exp 1 / K) ^ (K * (m : ℝ) * α) := by
    have hrhs : (Real.exp 1 / K) ^ (K * (m : ℝ) * α) =
        Real.exp (t * (1 - Real.log K)) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < Real.exp 1 / K)]
      congr 1
      rw [Real.log_div (Real.exp_ne_zero 1) (ne_of_gt hKpos), Real.log_exp, ht]
      ring
    rw [hrhs]
    apply lt_of_le_of_lt hbound
    apply Real.exp_lt_exp.mpr
    have hmα : (0 : ℝ) < m * α := by positivity
    rw [ht]
    nlinarith [hmα]
  have hsecond : Audit.A7508.binProb m α K <
      Real.exp (-(δ / (2 * ε ^ 2)) * ε ^ 2 * K * (m : ℝ) * α) := by
    apply lt_of_le_of_lt hbound
    apply Real.exp_lt_exp.mpr
    have hg : δ < Real.log K - 1 + 1 / K := by
      have hx : (1 : ℝ) < K / (1 + ε) := by
        rw [lt_div_iff₀ h1ε]
        linarith
      have hlog : 1 - (1 + ε) / K < Real.log (K / (1 + ε)) := by
        have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < (1 + ε) / K by positivity)
          (by
            intro hcon
            have : (1 + ε : ℝ) = K := by
              field_simp at hcon
              linarith
            linarith)
        rw [Real.log_div (ne_of_gt h1ε) (ne_of_gt hKpos)] at h
        rw [Real.log_div (ne_of_gt hKpos) (ne_of_gt h1ε)]
        linarith
      rw [Real.log_div (ne_of_gt hKpos) (ne_of_gt h1ε)] at hlog
      rw [hδ]
      have hfrac1 : ε / K < ε / (1 + ε) :=
        div_lt_div_of_pos_left hε h1ε hK
      have hfrac2 : ε / (1 + ε) = 1 - 1 / (1 + ε) := by field_simp; ring
      have hfrac3 : (1 + ε) / K = 1 / K + ε / K := by field_simp
      linarith
    have hC : (δ / (2 * ε ^ 2)) * ε ^ 2 = δ / 2 := by field_simp
    have hmα : (0 : ℝ) < m * α := by positivity
    have hkey : (δ / 2) * K < K * Real.log K - K + 1 := by
      have hδ2 : δ / 2 < Real.log K - 1 + 1 / K := by linarith
      have := mul_lt_mul_of_pos_left hδ2 hKpos
      have hKinv : K * (1 / K) = 1 := by field_simp
      nlinarith [this, hKinv]
    have hexp : -(δ / (2 * ε ^ 2)) * ε ^ 2 * K * (m : ℝ) * α =
        -((δ / 2) * K) * (m * α) := by
      rw [show -(δ / (2 * ε ^ 2)) * ε ^ 2 = -(δ / 2) by
        field_simp]
      ring
    rw [hexp]
    have := mul_lt_mul_of_pos_right hkey hmα
    linarith
  exact lt_min hfirst hsecond

end Sub.S9675
