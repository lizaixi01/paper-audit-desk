import Mathlib
import Audit.A4062
import Audit.A4062s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7534

/-- 二次特征：原版 eta 与第二版 quadChar 数值相同。 -/
theorem eta_eq_quadChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (a : K) :
    Audit.A4062.eta a = Audit.A4062s2.quadChar a := by
  unfold Audit.A4062.eta Audit.A4062s2.quadChar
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
    Audit.A4062.cOmega c d i = Audit.A4062s2.spectralWeight c d i := by
  unfold Audit.A4062.cOmega Audit.A4062s2.spectralWeight Audit.A4062s2.preimageCount
  rfl

/-- 有理数上的写法差异：(1/4) * y = y / 4。 -/
theorem mul_one_div_four {y : ℚ} : (1 / 4 : ℚ) * y = y / 4 := by
  rw [div_eq_mul_inv, one_mul]
  exact mul_comm ((4 : ℚ)⁻¹) y

theorem solution : Audit.A4062.claim_2 ↔ Audit.A4062s2.claim_1 := by
  constructor
  · intro h
    intro p n K hFK hFinK hDecK hp ho hn hcard
    have hsplit := h p n K hp ho hn hcard
    rcases hsplit with ⟨hpos, hneg⟩
    constructor
    · intro hq
      have hq' : Audit.A4062.eta (-1 : K) = -1 := by
        rw [eta_eq_quadChar]
        exact hq
      have hh := hneg hq'
      rw [cOmega_eq_spectralWeight] at hh
      rcases hh with ⟨h0, h2, h3, h4⟩
      constructor
      · exact h0
      · constructor
        · exact h2
        · constructor
          · exact h3
          · exact h4
    · intro hq
      have hq' : Audit.A4062.eta (-1 : K) = 1 := by
        rw [eta_eq_quadChar]
        exact hq
      have hh := hpos hq'
      rw [cOmega_eq_spectralWeight] at hh
      rcases hh with ⟨h0, h1, h3⟩
      constructor
      · exact h0
      · constructor
        · exact h1
        · exact h3
  · intro h
    intro p n K hFK hFinK hDecK hp ho hn hcard
    have hsplit := h p n K hp ho hn hcard
    rcases hsplit with ⟨hneg, hpos⟩
    constructor
    · intro hq
      have hq' : Audit.A4062s2.quadChar (-1 : K) = 1 := by
        rw [← eta_eq_quadChar]
        exact hq
      have hh := hpos hq'
      rw [← cOmega_eq_spectralWeight] at hh
      rcases hh with ⟨h0, h1, h3⟩
      constructor
      · exact h0
      · constructor
        · exact h1
        · exact h3
    · intro hq
      have hq' : Audit.A4062s2.quadChar (-1 : K) = -1 := by
        rw [← eta_eq_quadChar]
        exact hq
      have hh := hneg hq'
      rw [← cOmega_eq_spectralWeight] at hh
      rcases hh with ⟨h0, h2, h3, h4⟩
      constructor
      · exact h0
      · constructor
        · exact h2
        · constructor
          · exact h3
          · exact h4

end Sub.S7534
