import Mathlib
import Audit.A4062
import Audit.A4062s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7798

/-- 二次特征：原版 eta 与第二版 quadChar 数值相同。 -/
theorem eta_eq_quadChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (a : K) :
    Audit.A4062.eta a = Audit.A4062s12.quadChar a := by
  unfold Audit.A4062.eta Audit.A4062s12.quadChar
  by_cases h0 : a = 0
  · simp [h0]
  · have hex : (∃ r : K, a = r * r) ↔ (∃ r : K, r * r = a) := by
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨r, hr.symm⟩
      · rintro ⟨r, hr⟩
        exact ⟨r, hr.symm⟩
    simp [h0, hex]

/-- 谱权重：原版 cOmega 与第二版 spectralWeight 数值相同。 -/
theorem cOmega_eq_spectralWeight {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (c : K) (d i : ℕ) :
    Audit.A4062.cOmega c d i = Audit.A4062s12.spectralWeight c d i := by
  unfold Audit.A4062.cOmega Audit.A4062s12.spectralWeight Audit.A4062s12.preimageCount
  rfl

/-- 曲线点数：原版 aTrace 与第二版 pointTrace 数值相同。 -/
theorem aTrace_eq_pointTrace {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) :
    Audit.A4062.aTrace c = Audit.A4062s12.pointTrace c := by
  unfold Audit.A4062.aTrace Audit.A4062s12.pointTrace
  rfl

/-- 有理数上的写法差异：(1/8) * y = y / 8。 -/
theorem mul_one_div_eight {y : ℚ} : (1 / 8 : ℚ) * y = y / 8 := by
  rw [div_eq_mul_inv, one_mul]
  exact mul_comm ((8 : ℚ)⁻¹) y

/-- 有理数上的写法差异：(1/4) * y = y / 4。 -/
theorem mul_one_div_four {y : ℚ} : (1 / 4 : ℚ) * y = y / 4 := by
  rw [div_eq_mul_inv, one_mul]
  exact mul_comm ((4 : ℚ)⁻¹) y

theorem solution : Audit.A4062.claim_12 ↔ Audit.A4062s12.claim_1 := by
  constructor
  · intro h
    intro p n K hFK hFinK hDecK hp ho hn hcard c hc0 hc1 hcm1 heta0 heta1 heta2
    have hq0 : Audit.A4062.eta (-1 : K) = -1 := by
      rw [eta_eq_quadChar]
      exact heta0
    have hq1 : Audit.A4062.eta (1 - c) = -1 := by
      rw [eta_eq_quadChar]
      exact heta1
    have hq2 : Audit.A4062.eta (1 + c) = 1 := by
      rw [eta_eq_quadChar]
      exact heta2
    have hh := h p n K hp ho hn hcard c hc0 hc1 hcm1 hq0 hq1 hq2
    constructor
    · have h1 := hh.1
      rw [aTrace_eq_pointTrace, mul_one_div_eight, eta_eq_quadChar,
        cOmega_eq_spectralWeight] at h1
      exact h1
    · constructor
      · have h2 := hh.2.1
        rw [aTrace_eq_pointTrace, mul_one_div_four, cOmega_eq_spectralWeight] at h2
        exact h2
      · have h3 := hh.2.2
        rw [aTrace_eq_pointTrace, mul_one_div_eight, eta_eq_quadChar,
          cOmega_eq_spectralWeight] at h3
        exact h3
  · intro h
    intro p n K hFK hFinK hDecK hp ho hn hcard c hc0 hc1 hcm1 heta0 heta1 heta2
    have hq0 : Audit.A4062s12.quadChar (-1 : K) = -1 := by
      rw [← eta_eq_quadChar]
      exact heta0
    have hq1 : Audit.A4062s12.quadChar (1 - c) = -1 := by
      rw [← eta_eq_quadChar]
      exact heta1
    have hq2 : Audit.A4062s12.quadChar (1 + c) = 1 := by
      rw [← eta_eq_quadChar]
      exact heta2
    have hh := h p n K hp ho hn hcard c hc0 hc1 hcm1 hq0 hq1 hq2
    constructor
    · have h1 := hh.1
      rw [← aTrace_eq_pointTrace, ← mul_one_div_eight, ← eta_eq_quadChar,
        ← cOmega_eq_spectralWeight] at h1
      exact h1
    · constructor
      · have h2 := hh.2.1
        rw [← aTrace_eq_pointTrace, ← mul_one_div_four, ← cOmega_eq_spectralWeight] at h2
        exact h2
      · have h3 := hh.2.2
        rw [← aTrace_eq_pointTrace, ← mul_one_div_eight, ← eta_eq_quadChar,
          ← cOmega_eq_spectralWeight] at h3
        exact h3

end Sub.S7798
