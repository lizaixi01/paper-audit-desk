import Mathlib
import Audit.A1652

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4425

noncomputable def Tv1652c1 (x y : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1 / 2 ∨ y ≤ 1 / 2) then 0 else min x y

noncomputable def Fv1652c1 (x y : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1 ∧ (x ≤ 1 / 2 ∨ x * y ≤ 1 / 2) then 0 else x * y

theorem aux1652_Tv_zero {x y : ℝ}
    (h : 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1 / 2 ∨ y ≤ 1 / 2)) :
    Tv1652c1 x y = 0 := by
  unfold Tv1652c1
  exact if_pos h

theorem aux1652_Tv_min {x y : ℝ}
    (h : ¬(0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1 / 2 ∨ y ≤ 1 / 2))) :
    Tv1652c1 x y = min x y := by
  unfold Tv1652c1
  exact if_neg h

theorem aux1652_Fv_zero {x y : ℝ}
    (h : 0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1 ∧ (x ≤ 1 / 2 ∨ x * y ≤ 1 / 2)) :
    Fv1652c1 x y = 0 := by
  unfold Fv1652c1
  exact if_pos h

theorem aux1652_Fv_mul {x y : ℝ}
    (h : ¬(0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1 ∧ (x ≤ 1 / 2 ∨ x * y ≤ 1 / 2))) :
    Fv1652c1 x y = x * y := by
  unfold Fv1652c1
  exact if_neg h

theorem aux1652_Tv_zero_left {y : ℝ} (hy : 0 ≤ y) : Tv1652c1 0 y = 0 := by
  rw [aux1652_Tv_min (fun h => lt_irrefl (0 : ℝ) h.1)]
  exact min_eq_left hy

theorem aux1652_Tv_zero_right {x : ℝ} (hx : 0 ≤ x) : Tv1652c1 x 0 = 0 := by
  rw [aux1652_Tv_min (fun h => lt_irrefl (0 : ℝ) h.2.2.1)]
  exact min_eq_right hx

theorem aux1652_Tv_one_left {y : ℝ} (hy : y ≤ 1) : Tv1652c1 1 y = y := by
  rw [aux1652_Tv_min (fun h => lt_irrefl (1 : ℝ) h.2.1)]
  exact min_eq_right hy

theorem aux1652_Tv_one_right {x : ℝ} (hx : x ≤ 1) : Tv1652c1 x 1 = x := by
  rw [aux1652_Tv_min (fun h => lt_irrefl (1 : ℝ) h.2.2.2.1)]
  exact min_eq_left hx

theorem aux1652_Tv_mid {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    Tv1652c1 x y = if (1 / 2 < x ∧ 1 / 2 < y) then min x y else 0 := by
  by_cases h : 1 / 2 < x ∧ 1 / 2 < y
  · rw [if_pos h]
    apply aux1652_Tv_min
    intro hc
    rcases hc.2.2.2.2 with hh | hh <;> linarith [h.1, h.2]
  · rw [if_neg h]
    apply aux1652_Tv_zero
    refine ⟨hx0, hx1, hy0, hy1, ?_⟩
    by_cases hx : 1 / 2 < x
    · right
      by_contra hgt
      exact h ⟨hx, lt_of_not_ge hgt⟩
    · left
      exact not_lt.mp hx

theorem solution : ¬ Audit.A1652.claim_1 := by
  have hmem01 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ∈ Set.Icc 0 1 :=
    fun x h0 h1 => Set.mem_Icc.mpr ⟨h0, h1⟩
  have hTmem : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      Tv1652c1 x y ∈ Set.Icc 0 1 := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    by_cases hc : (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1 / 2 ∨ y ≤ 1 / 2))
    · rw [aux1652_Tv_zero hc]
      exact hmem01 0 le_rfl (by norm_num)
    · rw [aux1652_Tv_min hc]
      exact hmem01 (min x y) (le_min hx0 hy0) (le_trans (min_le_left _ _) hx1)
  have hFmem : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      Fv1652c1 x y ∈ Set.Icc 0 1 := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    by_cases hc : (0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1 ∧ (x ≤ 1 / 2 ∨ x * y ≤ 1 / 2))
    · rw [aux1652_Fv_zero hc]
      exact hmem01 0 le_rfl (by norm_num)
    · rw [aux1652_Fv_mul hc]
      refine hmem01 (x * y) (mul_nonneg hx0 hy0) ?_
      calc x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 hx0
        _ = x := mul_one x
        _ ≤ 1 := hx1
  have hTcomm : ∀ x y : ℝ, Tv1652c1 x y = Tv1652c1 y x := by
    intro x y
    have hswap : (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1 / 2 ∨ y ≤ 1 / 2)) ↔
        (0 < y ∧ y < 1 ∧ 0 < x ∧ x < 1 ∧ (y ≤ 1 / 2 ∨ x ≤ 1 / 2)) := by
      constructor <;> intro h
      · exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
      · exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
    by_cases hc : (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1 / 2 ∨ y ≤ 1 / 2))
    · rw [aux1652_Tv_zero hc, aux1652_Tv_zero (hswap.mp hc)]
    · rw [aux1652_Tv_min hc, aux1652_Tv_min (fun hh => hc (hswap.mpr hh)), min_comm]
  have hTassoc : ∀ x y z : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
      Tv1652c1 x (Tv1652c1 y z) = Tv1652c1 (Tv1652c1 x y) z := by
    intro x y z hx hy hz
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    obtain ⟨hz0, hz1⟩ := Set.mem_Icc.mp hz
    by_cases hx0' : x = 0
    · subst hx0'
      rw [aux1652_Tv_zero_left (Set.mem_Icc.mp (hTmem y z hy hz)).1,
        aux1652_Tv_zero_left hy0, aux1652_Tv_zero_left hz0]
    by_cases hx1' : x = 1
    · subst hx1'
      rw [aux1652_Tv_one_left (Set.mem_Icc.mp (hTmem y z hy hz)).2,
        aux1652_Tv_one_left hy1]
    by_cases hy0' : y = 0
    · subst hy0'
      rw [aux1652_Tv_zero_left hz0, aux1652_Tv_zero_right hx0, aux1652_Tv_zero_left hz0]
    by_cases hy1' : y = 1
    · subst hy1'
      rw [aux1652_Tv_one_left hz1, aux1652_Tv_one_right hx1]
    by_cases hz0' : z = 0
    · subst hz0'
      rw [aux1652_Tv_zero_right (Set.mem_Icc.mp (hTmem x y hx hy)).1,
        aux1652_Tv_zero_right hy0, aux1652_Tv_zero_right hx0]
    by_cases hz1' : z = 1
    · subst hz1'
      rw [aux1652_Tv_one_right (Set.mem_Icc.mp (hTmem x y hx hy)).2,
        aux1652_Tv_one_right hy1]
    have hx01 : 0 < x ∧ x < 1 :=
      ⟨lt_of_le_of_ne hx0 (fun h => hx0' h.symm), lt_of_le_of_ne hx1 hx1'⟩
    have hy01 : 0 < y ∧ y < 1 :=
      ⟨lt_of_le_of_ne hy0 (fun h => hy0' h.symm), lt_of_le_of_ne hy1 hy1'⟩
    have hz01 : 0 < z ∧ z < 1 :=
      ⟨lt_of_le_of_ne hz0 (fun h => hz0' h.symm), lt_of_le_of_ne hz1 hz1'⟩
    rw [aux1652_Tv_mid hy01.1 hy01.2 hz01.1 hz01.2,
      aux1652_Tv_mid hx01.1 hx01.2 hy01.1 hy01.2]
    by_cases hyz : 1 / 2 < y ∧ 1 / 2 < z <;> by_cases hxy : 1 / 2 < x ∧ 1 / 2 < y
    · rw [if_pos hyz, if_pos hxy,
        aux1652_Tv_mid hx01.1 hx01.2 (lt_min hy01.1 hz01.1)
          (lt_of_le_of_lt (min_le_left _ _) hy01.2),
        if_pos ⟨hxy.1, lt_min hyz.1 hyz.2⟩,
        aux1652_Tv_mid (lt_min hx01.1 hy01.1) (lt_of_le_of_lt (min_le_left _ _) hx01.2)
          hz01.1 hz01.2,
        if_pos ⟨lt_min hxy.1 hxy.2, hyz.2⟩]
      exact (min_assoc x y z).symm
    · rw [if_pos hyz, if_neg hxy, aux1652_Tv_zero_left hz01.1.le,
        aux1652_Tv_mid hx01.1 hx01.2 (lt_min hy01.1 hz01.1)
          (lt_of_le_of_lt (min_le_left _ _) hy01.2),
        if_neg (fun hh => hxy ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_left _ _)⟩)]
    · rw [if_neg hyz, if_pos hxy, aux1652_Tv_zero_right hx01.1.le,
        aux1652_Tv_mid (lt_min hx01.1 hy01.1) (lt_of_le_of_lt (min_le_left _ _) hx01.2)
          hz01.1 hz01.2,
        if_neg (fun hh => hyz ⟨lt_of_lt_of_le hh.1 (min_le_right _ _), hh.2⟩)]
    · rw [if_neg hyz, if_neg hxy, aux1652_Tv_zero_right hx01.1.le,
        aux1652_Tv_zero_left hz01.1.le]
  have hTmono : ∀ x y z : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
      y ≤ z → Tv1652c1 x y ≤ Tv1652c1 x z := by
    intro x y z hx hy hz hyz
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    obtain ⟨hz0, hz1⟩ := Set.mem_Icc.mp hz
    by_cases hxzc : (0 < x ∧ x < 1 ∧ 0 < z ∧ z < 1 ∧ (x ≤ 1 / 2 ∨ z ≤ 1 / 2))
    · rw [aux1652_Tv_zero hxzc]
      by_cases hy0' : y = 0
      · subst hy0'
        rw [aux1652_Tv_zero_right hx0]
      · have hypos : 0 < y := lt_of_le_of_ne hy0 (fun h => hy0' h.symm)
        have hylt : y < 1 := lt_of_le_of_lt hyz hxzc.2.2.2.1
        have hdisj : x ≤ 1 / 2 ∨ y ≤ 1 / 2 :=
          hxzc.2.2.2.2.imp id (fun hh => le_trans hyz hh)
        rw [aux1652_Tv_zero ⟨hxzc.1, hxzc.2.1, hypos, hylt, hdisj⟩]
    · rw [aux1652_Tv_min hxzc]
      have hle : Tv1652c1 x y ≤ min x y := by
        by_cases hyc : (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1 / 2 ∨ y ≤ 1 / 2))
        · rw [aux1652_Tv_zero hyc]
          exact le_min hx0 hy0
        · rw [aux1652_Tv_min hyc]
      exact le_trans hle (min_le_min le_rfl hyz)
  have hTid : ∀ x : ℝ, x ∈ Set.Icc 0 1 → Tv1652c1 x 1 = x := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    rw [aux1652_Tv_min (fun h => lt_irrefl (1 : ℝ) h.2.2.2.1), min_eq_left hx1]
  have hHom : ∀ x y lam : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → lam ∈ Set.Icc 0 1 →
      Tv1652c1 (lam * x) (lam * y) = Fv1652c1 lam (Tv1652c1 x y) := by
    intro x y lam hx hy hlam
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    obtain ⟨hlam0, hlam1⟩ := Set.mem_Icc.mp hlam
    by_cases hlamz : lam = 0
    · subst hlamz
      simp only [zero_mul]
      rw [aux1652_Tv_zero_left le_rfl,
        aux1652_Fv_mul (fun h => lt_irrefl (0 : ℝ) h.1), zero_mul]
    by_cases hlamo : lam = 1
    · subst hlamo
      simp only [one_mul]
      rw [aux1652_Fv_mul (fun h => lt_irrefl (1 : ℝ) h.2.1), one_mul]
    have hlpos : 0 < lam := lt_of_le_of_ne hlam0 (fun h => hlamz h.symm)
    have hllt : lam < 1 := lt_of_le_of_ne hlam1 hlamo
    have hnotF0 : ¬(0 < lam ∧ lam < 1 ∧ 0 < lam * 0 ∧ lam * 0 < 1 ∧
        (lam ≤ 1 / 2 ∨ lam * 0 ≤ 1 / 2)) := by
      intro h
      rw [mul_zero] at h
      exact lt_irrefl (0 : ℝ) h.2.2.1
    by_cases hxy0 : x = 0 ∨ y = 0
    · rcases hxy0 with rfl | rfl
      · rw [aux1652_Tv_zero_left hy0, mul_zero,
          aux1652_Tv_zero_left (mul_nonneg hlam0 hy0), aux1652_Fv_mul hnotF0, mul_zero]
      · rw [aux1652_Tv_zero_right hx0, mul_zero,
          aux1652_Tv_zero_right (mul_nonneg hlam0 hx0), aux1652_Fv_mul hnotF0, mul_zero]
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (fun h => hxy0 (Or.inl h.symm))
    have hypos : 0 < y := lt_of_le_of_ne hy0 (fun h => hxy0 (Or.inr h.symm))
    have hpx : 0 < lam * x := mul_pos hlpos hxpos
    have hpy : 0 < lam * y := mul_pos hlpos hypos
    have hplx : lam * x < 1 := by
      calc lam * x ≤ lam * 1 := mul_le_mul_of_nonneg_left hx1 hlpos.le
        _ = lam := mul_one lam
        _ < 1 := hllt
    have hply : lam * y < 1 := by
      calc lam * y ≤ lam * 1 := mul_le_mul_of_nonneg_left hy1 hlpos.le
        _ = lam := mul_one lam
        _ < 1 := hllt
    by_cases hcondxy : (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1 / 2 ∨ y ≤ 1 / 2))
    · rw [aux1652_Tv_zero hcondxy, aux1652_Fv_mul hnotF0, mul_zero]
      apply aux1652_Tv_zero
      refine ⟨hpx, hplx, hpy, hply, ?_⟩
      rcases hcondxy.2.2.2.2 with hh | hh
      · left
        calc lam * x ≤ 1 * x := mul_le_mul_of_nonneg_right hlam1 hx0
          _ = x := one_mul x
          _ ≤ 1 / 2 := hh
      · right
        calc lam * y ≤ 1 * y := mul_le_mul_of_nonneg_right hlam1 hy0
          _ = y := one_mul y
          _ ≤ 1 / 2 := hh
    · have htmin : Tv1652c1 x y = min x y := aux1652_Tv_min hcondxy
      rw [htmin]
      by_cases hcondF : (0 < lam ∧ lam < 1 ∧ 0 < lam * min x y ∧ lam * min x y < 1 ∧
          (lam ≤ 1 / 2 ∨ lam * min x y ≤ 1 / 2))
      · rw [aux1652_Fv_zero hcondF]
        apply aux1652_Tv_zero
        refine ⟨hpx, hplx, hpy, hply, ?_⟩
        rcases hcondF.2.2.2.2 with hh | hh
        · left
          calc lam * x ≤ lam * 1 := mul_le_mul_of_nonneg_left hx1 hlpos.le
            _ = lam := mul_one lam
            _ ≤ 1 / 2 := hh
        · rcases min_choice x y with hm | hm
          · left
            rw [hm] at hh
            exact hh
          · right
            rw [hm] at hh
            exact hh
      · rw [aux1652_Fv_mul hcondF]
        have hnotT : ¬(0 < lam * x ∧ lam * x < 1 ∧ 0 < lam * y ∧ lam * y < 1 ∧
            (lam * x ≤ 1 / 2 ∨ lam * y ≤ 1 / 2)) := by
          intro hc
          apply hcondF
          refine ⟨hlpos, hllt, mul_pos hlpos (lt_min hxpos hypos), ?_, ?_⟩
          · calc lam * min x y ≤ lam * 1 :=
                mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) hx1) hlpos.le
              _ = lam := mul_one lam
              _ < 1 := hllt
          · rcases hc.2.2.2.2 with hh | hh
            · right
              exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hlpos.le) hh
            · right
              exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hlpos.le) hh
        rw [aux1652_Tv_min hnotT]
        rcases le_total x y with hle | hle
        · rw [min_eq_left hle, min_eq_left (mul_le_mul_of_nonneg_left hle hlpos.le)]
        · rw [min_eq_right hle, min_eq_right (mul_le_mul_of_nonneg_left hle hlpos.le)]
  have hGen : Audit.A1652.GenPseudoHomog Tv1652c1 Fv1652c1 :=
    ⟨⟨hTmem, fun x y _ _ => hTcomm x y, hTassoc, hTmono, hTid⟩, hFmem, hHom⟩
  intro hclaim
  have hiff := hclaim Tv1652c1 Fv1652c1
  have hm14 : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := hmem01 _ (by norm_num) (by norm_num)
  have hm12 : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := hmem01 _ (by norm_num) (by norm_num)
  have hm34 : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := hmem01 _ (by norm_num) (by norm_num)
  have hT14 : Tv1652c1 (1 / 4 : ℝ) (1 / 4 : ℝ) = 0 :=
    aux1652_Tv_zero ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  have hT34 : Tv1652c1 (3 / 4 : ℝ) (3 / 4 : ℝ) = 3 / 4 := by
    rw [aux1652_Tv_min (by norm_num), min_self]
  have hT1234 : Tv1652c1 (1 / 2 : ℝ) (3 / 4 : ℝ) = 0 :=
    aux1652_Tv_zero ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl le_rfl⟩
  rcases hiff.mp hGen with hb | hb | hb | hb | hb | hb
  · have hEq := hb.1 (1 / 4 : ℝ) (1 / 4 : ℝ) hm14 hm14
    rw [hT14, min_self] at hEq
    norm_num at hEq
  · obtain ⟨β, hβ, hTβ, hFβ⟩ := hb
    have hβ0 : β ≠ 0 := ne_of_gt hβ
    have hspos : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    have hs1 : (1 : ℝ) < (2 : ℝ) ^ β := by
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero (2 : ℝ)).symm
        _ < (2 : ℝ) ^ β := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hβ
    have hinv1 : ((2 : ℝ) ^ β)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
    have hinvpos : 0 < ((2 : ℝ) ^ β)⁻¹ := inv_pos.mpr hspos
    set t : ℝ := (1 - ((2 : ℝ) ^ β)⁻¹ / 2) ^ β⁻¹ with htdef
    have hbase0 : 0 < 1 - ((2 : ℝ) ^ β)⁻¹ / 2 := by linarith
    have hbase1 : 1 - ((2 : ℝ) ^ β)⁻¹ / 2 < 1 := by linarith
    have htpos : 0 < t := by
      rw [htdef]
      exact Real.rpow_pos_of_pos hbase0 _
    have htlt1 : t < 1 := by
      rw [htdef]
      exact Real.rpow_lt_one hbase0.le hbase1 (inv_pos.mpr hβ)
    have htβ : t ^ β = 1 - ((2 : ℝ) ^ β)⁻¹ / 2 := by
      rw [htdef, ← Real.rpow_mul hbase0.le, inv_mul_cancel₀ hβ0, Real.rpow_one]
    have hhalfβ : ((1 / 2 : ℝ)) ^ β = ((2 : ℝ) ^ β)⁻¹ := by
      have e : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [e]
      exact Real.inv_rpow (by norm_num) β
    have hTval : Tv1652c1 (1 / 2 : ℝ) t = 0 :=
      aux1652_Tv_zero ⟨by norm_num, by norm_num, htpos, htlt1, Or.inl le_rfl⟩
    have hmt : t ∈ Set.Icc 0 1 := hmem01 t htpos.le htlt1.le
    have hEq := (hTβ (1 / 2 : ℝ) t hm12 hmt).1 (by norm_num) htpos
    rw [hTval, hhalfβ, htβ] at hEq
    have hsum : ((2 : ℝ) ^ β)⁻¹ + (1 - ((2 : ℝ) ^ β)⁻¹ / 2) - 1 = ((2 : ℝ) ^ β)⁻¹ / 2 := by
      ring
    rw [hsum] at hEq
    have hpos : 0 < (max (((2 : ℝ) ^ β)⁻¹ / 2) 0) ^ β⁻¹ :=
      Real.rpow_pos_of_pos (lt_max_iff.mpr (Or.inl (by linarith))) _
    exact (ne_of_gt hpos) hEq.symm
  · have hEq := hb.1 (1 / 4 : ℝ) (1 / 4 : ℝ) hm14 hm14
    rw [hT14] at hEq
    norm_num at hEq
  · obtain ⟨β, hβ, hTβ, hFβ⟩ := hb
    have hspos : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    have hslt1 : (2 : ℝ) ^ β < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
    have hinv1 : (1 : ℝ) < ((2 : ℝ) ^ β)⁻¹ := (one_lt_inv₀ hspos).mpr hslt1
    have hhalfβ : ((1 / 2 : ℝ)) ^ β = ((2 : ℝ) ^ β)⁻¹ := by
      have e : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [e]
      exact Real.inv_rpow (by norm_num) β
    have hTval : Tv1652c1 (1 / 2 : ℝ) (1 / 2 : ℝ) = 0 :=
      aux1652_Tv_zero ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl le_rfl⟩
    have hEq := (hTβ (1 / 2 : ℝ) (1 / 2 : ℝ) hm12 hm12).1 (by norm_num) (by norm_num)
    rw [hTval, hhalfβ] at hEq
    have hbasepos : 0 < ((2 : ℝ) ^ β)⁻¹ + ((2 : ℝ) ^ β)⁻¹ - 1 := by linarith
    have hpos : 0 < (((2 : ℝ) ^ β)⁻¹ + ((2 : ℝ) ^ β)⁻¹ - 1) ^ β⁻¹ :=
      Real.rpow_pos_of_pos hbasepos _
    exact (ne_of_gt hpos) hEq.symm
  · obtain ⟨c, hc, hT5, hF5⟩ := hb
    obtain ⟨hc0, hc1⟩ := Set.mem_Ioo.mp hc
    by_cases hc05 : c ≤ 1 / 2
    · have hEq := (hT5 (1 / 2 : ℝ) (3 / 4 : ℝ) hm12 hm34).2
        (Or.inr ⟨hc05, by norm_num, le_trans hc05 (by norm_num), by norm_num⟩)
      rw [hT1234, min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)] at hEq
      norm_num at hEq
    · have hcgt : 1 / 2 < c := lt_of_not_ge hc05
      have hu1 : 1 / 2 < (1 / 2 + c) / 2 := by linarith
      have hu2 : (1 / 2 + c) / 2 < c := by linarith
      have hu3 : (1 / 2 + c) / 2 < 1 := by linarith
      have hu0 : 0 < (1 / 2 + c) / 2 := by linarith
      have hmu : (1 / 2 + c) / 2 ∈ Set.Icc 0 1 := hmem01 _ hu0.le hu3.le
      have hEq := (hT5 ((1 / 2 + c) / 2) ((1 / 2 + c) / 2) hmu hmu).1
        ⟨hu0, hu3, hu0, hu3, fun hh => (not_le_of_gt hu2) hh.1⟩
      have hTv : Tv1652c1 ((1 / 2 + c) / 2) ((1 / 2 + c) / 2) = (1 / 2 + c) / 2 := by
        rw [aux1652_Tv_min (by
          intro hh
          rcases hh.2.2.2.2 with hle | hle <;> linarith), min_self]
      rw [hTv] at hEq
      exact (ne_of_gt hu0) hEq
  · have hEq := (hb.1 (3 / 4 : ℝ) (3 / 4 : ℝ) hm34 hm34).1 ⟨by norm_num, by norm_num⟩
    rw [hT34] at hEq
    norm_num at hEq

end Sub.S4425
