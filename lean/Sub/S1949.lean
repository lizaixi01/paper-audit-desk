import Mathlib
import Audit.A1652

set_option autoImplicit false

namespace Sub.S1949

theorem solution : Audit.A1652.claim_3 := by
  intro T F hG
  unfold Audit.A1652.GenPseudoHomog at hG
  obtain ⟨hT, hFmap, hEq⟩ := hG
  unfold Audit.A1652.IsTNorm at hT
  obtain ⟨hTmap, hTcomm, hTassoc, hTmono, hTid⟩ := hT
  have hm0 : (0 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩
  have hm1 : (1 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨by norm_num, le_refl 1⟩
  have hFormula : ∀ lam z : ℝ, lam ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → F lam z = T (lam * z) lam := by
    intro lam z hlam hz
    have h := hEq z 1 lam hz hm1 hlam
    rw [hTid z hz, mul_one] at h
    exact h.symm
  have hmem_mul : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → x * y ∈ Set.Icc 0 1 := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    refine Set.mem_Icc.mpr ⟨mul_nonneg hx0 hy0, ?_⟩
    calc x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 hx0
    _ = x := mul_one x
    _ ≤ 1 := hx1
  have hidem_of_symm : (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = F y x) → ∀ x : ℝ, x ∈ Set.Icc 0 1 → T x x = x := by
    intro hsym x hx
    have hf1 : F x 1 = T x x := by
      have h := hFormula x 1 hx hm1
      rwa [mul_one] at h
    have hf2 : F 1 x = x := by
      have h := hFormula 1 x hm1 hx
      rwa [one_mul, hTid x hx] at h
    rw [hsym x 1 hx hm1, hf2] at hf1
    exact hf1.symm
  have hidem_of_F1 : (∀ x : ℝ, x ∈ Set.Icc 0 1 → F x 1 = x) → ∀ x : ℝ, x ∈ Set.Icc 0 1 → T x x = x := by
    intro hF1 x hx
    have hf1 : F x 1 = T x x := by
      have h := hFormula x 1 hx hm1
      rwa [mul_one] at h
    rw [hF1 x hx] at hf1
    exact hf1.symm
  have hTmin_of_idem : (∀ x : ℝ, x ∈ Set.Icc 0 1 → T x x = x) → ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = min x y := by
    intro hid x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]
      apply le_antisymm
      · have hle := hTmono x y 1 hx hy hm1 hy1
        rwa [hTid x hx] at hle
      · have hle := hTmono x x y hx hx hy hxy
        rwa [hid x hx] at hle
    · rw [min_eq_right hxy]
      apply le_antisymm
      · have hle := hTmono y x 1 hy hx hm1 hx1
        rw [hTid y hy] at hle
        rw [hTcomm x y hx hy]
        exact hle
      · have hle := hTmono y y x hy hy hx hxy
        rw [hid y hy] at hle
        rw [hTcomm x y hx hy]
        exact hle
  have hFmul_of_idem : (∀ x : ℝ, x ∈ Set.Icc 0 1 → T x x = x) → ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y := by
    intro hid x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    rw [hFormula x y hx hy, hTmin_of_idem hid (x * y) x (hmem_mul x y hx hy) hx]
    apply min_eq_left
    calc x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 hx0
    _ = x := mul_one x
  have hTmin_of_Fmul : (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y) → ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = min x y := by
    intro hF x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    have hT0 : ∀ z : ℝ, z ∈ Set.Icc 0 1 → T 0 z = 0 := by
      intro z hz
      have hf := hFormula z 0 hz hm0
      rw [hF z 0 hz hm0] at hf
      simpa using hf.symm
    by_cases hxz : x = 0
    · subst hxz
      rw [min_eq_left hy0, hT0 y hy]
    by_cases hyz : y = 0
    · subst hyz
      rw [min_eq_right hx0, hTcomm x 0 hx hm0]
      exact hT0 x hx
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (fun h => hxz h.symm)
    have hypos : 0 < y := lt_of_le_of_ne hy0 (fun h => hyz h.symm)
    rcases le_total x y with hxy | hxy
    · have hzmem : x / y ∈ Set.Icc 0 1 := by
        refine Set.mem_Icc.mpr ⟨div_nonneg hx0 hypos.le, ?_⟩
        rw [div_le_one hypos]
        exact hxy
      have hf := hFormula y (x / y) hy hzmem
      rw [hF y (x / y) hy hzmem, mul_div_cancel₀ x hypos.ne'] at hf
      rw [min_eq_left hxy]
      exact hf.symm
    · have hzmem : y / x ∈ Set.Icc 0 1 := by
        refine Set.mem_Icc.mpr ⟨div_nonneg hy0 hxpos.le, ?_⟩
        rw [div_le_one hxpos]
        exact hxy
      have hf := hFormula x (y / x) hx hzmem
      rw [hF x (y / x) hx hzmem, mul_div_cancel₀ y hxpos.ne'] at hf
      rw [min_eq_right hxy, hTcomm x y hx hy]
      exact hf.symm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hTmin x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    rw [hFormula x y hx hy, hTmin (x * y) x (hmem_mul x y hx hy) hx]
    apply min_eq_left
    calc x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 hx0
    _ = x := mul_one x
  · intro hFmul x y hx hy
    exact hTmin_of_Fmul hFmul x y hx hy
  · intro hFmul x y hx hy
    rw [hFmul x y hx hy, hFmul y x hy hx, mul_comm]
  · intro hsym x y hx hy
    exact hFmul_of_idem (hidem_of_symm hsym) x y hx hy
  · intro hsym x hx
    have hf1 : F x 1 = T x x := by
      have h := hFormula x 1 hx hm1
      rwa [mul_one] at h
    rw [hf1, hidem_of_symm hsym x hx]
  · intro hF1 x y hx hy
    have hid := hidem_of_F1 hF1
    rw [hFmul_of_idem hid x y hx hy, hFmul_of_idem hid y x hy hx, mul_comm]

end Sub.S1949
