import Mathlib

set_option autoImplicit false

namespace Audit.A2587

open Filter Topology

/-- Auxiliary predicate: t-norm properties on the unit interval, for total functions. -/
def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y ∈ Set.Icc 0 1) ∧
  (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = T y x) ∧
  (∀ x y z : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
    T x (T y z) = T (T x y) z) ∧
  (∀ x y z : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → y ≤ z →
    T x y ≤ T x z) ∧
  (∀ x : ℝ, x ∈ Set.Icc 0 1 → T x 1 = x)

/-- Auxiliary predicate: T is general pseudo-homogeneous with respect to F. -/
def GenPseudoHomog (T F : ℝ → ℝ → ℝ) : Prop :=
  IsTNorm T ∧
  (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y ∈ Set.Icc 0 1) ∧
  (∀ x y lam : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → lam ∈ Set.Icc 0 1 →
    T (lam * x) (lam * y) = F lam (T x y))

/-- Auxiliary predicate: continuity on the unit square. -/
def ContOnSq (G : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

theorem icc01_mul_mem {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : x * y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
  obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
  refine Set.mem_Icc.mpr ⟨mul_nonneg hx0 hy0, ?_⟩
  calc x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 hx0
  _ = x := mul_one x
  _ ≤ 1 := hx1

/-- Counterexample t-norm: zero when both arguments lie in the open unit
square and the minimum does not exceed one half, otherwise the minimum. -/
noncomputable def tHalf (x y : ℝ) : ℝ :=
  if (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1/2 ∨ y ≤ 1/2)) then 0 else min x y

/-- The binary function paired with tHalf. -/
noncomputable def fHalf (x y : ℝ) : ℝ := tHalf x (x * y)

theorem tHalf_cases {x y : ℝ} :
    (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1/2 ∨ y ≤ 1/2) ∧ tHalf x y = 0) ∨
    (¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1/2 ∨ y ≤ 1/2)) ∧
      tHalf x y = min x y) := by
  unfold tHalf
  split_ifs with h
  · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩
  · exact Or.inr ⟨h, rfl⟩

theorem tHalf_eq_zero_or_min (x y : ℝ) : tHalf x y = 0 ∨ tHalf x y = min x y := by
  rcases tHalf_cases (x := x) (y := y) with h | h
  · exact Or.inl h.2.2.2.2.2
  · exact Or.inr h.2

theorem tHalf_comm (x y : ℝ) : tHalf x y = tHalf y x := by
  unfold tHalf
  by_cases h : (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1/2 ∨ y ≤ 1/2))
  · have h' : (0 < y ∧ y < 1 ∧ 0 < x ∧ x < 1 ∧ (y ≤ 1/2 ∨ x ≤ 1/2)) :=
      ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
    rw [if_pos h, if_pos h']
  · have h' : ¬ (0 < y ∧ y < 1 ∧ 0 < x ∧ x < 1 ∧ (y ≤ 1/2 ∨ x ≤ 1/2)) := by
      intro hh
      exact h ⟨hh.2.2.1, hh.2.2.2.1, hh.1, hh.2.1, hh.2.2.2.2.symm⟩
    rw [if_neg h, if_neg h', min_comm]

theorem tHalf_eq_zero_of {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (hy1 : y < 1) (h : x ≤ 1/2 ∨ y ≤ 1/2) : tHalf x y = 0 :=
  if_pos ⟨hx0, hx1, hy0, hy1, h⟩

theorem tHalf_eq_min_of_not {x y : ℝ}
    (h : ¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ (x ≤ 1/2 ∨ y ≤ 1/2))) :
    tHalf x y = min x y :=
  if_neg h

theorem tHalf_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : tHalf x y ∈ Set.Icc (0 : ℝ) 1 := by
  rcases tHalf_eq_zero_or_min x y with h | h
  · rw [h]
    exact Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩
  · rw [h]
    exact Set.mem_Icc.mpr ⟨le_min (Set.mem_Icc.mp hx).1 (Set.mem_Icc.mp hy).1,
      le_trans (min_le_left x y) (Set.mem_Icc.mp hx).2⟩

theorem tHalf_one_right {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tHalf x 1 = x := by
  have hcond : ¬ (0 < x ∧ x < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) < 1 ∧
      (x ≤ 1/2 ∨ (1 : ℝ) ≤ 1/2)) := by
    rintro ⟨-, -, -, h, -⟩
    exact (lt_irrefl (1 : ℝ)) h
  rw [tHalf_eq_min_of_not hcond, min_eq_left (Set.mem_Icc.mp hx).2]

theorem tHalf_zero_right {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tHalf x 0 = 0 := by
  have hcond : ¬ (0 < x ∧ x < (1 : ℝ) ∧ 0 < (0 : ℝ) ∧ (0 : ℝ) < 1 ∧
      (x ≤ 1/2 ∨ (0 : ℝ) ≤ 1/2)) := by
    rintro ⟨-, -, h, -, -⟩
    exact (lt_irrefl (0 : ℝ)) h
  rw [tHalf_eq_min_of_not hcond, min_eq_right (Set.mem_Icc.mp hx).1]

theorem tHalf_one_left {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : tHalf 1 y = y := by
  rw [tHalf_comm]
  exact tHalf_one_right hy

theorem tHalf_zero_left {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : tHalf 0 y = 0 := by
  rw [tHalf_comm]
  exact tHalf_zero_right hy

theorem tHalf_diag_zero {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (h2 : x ≤ 1/2) :
    tHalf x x = 0 :=
  tHalf_eq_zero_of h0 h1 h0 h1 (Or.inl h2)

theorem tHalf_diag_self {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (h2 : 1/2 < x) :
    tHalf x x = x := by
  have hcond : ¬ (0 < x ∧ x < 1 ∧ 0 < x ∧ x < 1 ∧ (x ≤ 1/2 ∨ x ≤ 1/2)) := by
    rintro ⟨-, -, -, -, hdis⟩
    rcases hdis with h | h <;> linarith
  rw [tHalf_eq_min_of_not hcond, min_self]

theorem tHalf_mono {x x' y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx' : x' ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxx' : x ≤ x') :
    tHalf x y ≤ tHalf x' y := by
  rcases tHalf_eq_zero_or_min x y with h | h
  · rw [h]
    exact (Set.mem_Icc.mp (tHalf_mem_Icc hx' hy)).1
  · rw [h]
    rcases tHalf_cases (x := x') (y := y) with
      ⟨hx'0, hx'1, hy0, hy1, hdis, hz'⟩ | ⟨-, hmin'⟩
    · rw [hz']
      have hmin0 : min x y = 0 := by
        by_cases hx0 : x = 0
        · rw [hx0, min_eq_left (Set.mem_Icc.mp hy).1]
        · have hxpos : 0 < x :=
            lt_of_le_of_ne (Set.mem_Icc.mp hx).1 (fun hh => hx0 hh.symm)
          have hxlt : x < 1 := lt_of_le_of_lt hxx' hx'1
          have hcond : tHalf x y = 0 := tHalf_eq_zero_of hxpos hxlt hy0 hy1 (by
            rcases hdis with hd | hd
            · exact Or.inl (le_trans hxx' hd)
            · exact Or.inr hd)
          rw [h] at hcond
          exact hcond
      exact hmin0.le
    · rw [hmin']
      exact min_le_min hxx' le_rfl

theorem tHalf_assoc {a b c : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    tHalf a (tHalf b c) = tHalf (tHalf a b) c := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [tHalf_zero_left (tHalf_mem_Icc hb hc), tHalf_zero_left hb,
      tHalf_zero_left hc]
  by_cases hb0 : b = 0
  · subst hb0
    rw [tHalf_zero_left hc, tHalf_zero_right ha, tHalf_zero_left hc]
  by_cases hc0 : c = 0
  · subst hc0
    rw [tHalf_zero_right hb, tHalf_zero_right ha,
      tHalf_zero_right (tHalf_mem_Icc ha hb)]
  by_cases ha1 : a = 1
  · subst ha1
    rw [tHalf_one_left (tHalf_mem_Icc hb hc), tHalf_one_left hb]
  by_cases hb1 : b = 1
  · subst hb1
    rw [tHalf_one_left hc, tHalf_one_right ha]
  by_cases hc1 : c = 1
  · subst hc1
    rw [tHalf_one_right hb, tHalf_one_right (tHalf_mem_Icc ha hb)]
  have haI := Set.mem_Icc.mp ha
  have hbI := Set.mem_Icc.mp hb
  have hcI := Set.mem_Icc.mp hc
  have ha0' : 0 < a := lt_of_le_of_ne haI.1 (fun h => ha0 h.symm)
  have hb0' : 0 < b := lt_of_le_of_ne hbI.1 (fun h => hb0 h.symm)
  have hc0' : 0 < c := lt_of_le_of_ne hcI.1 (fun h => hc0 h.symm)
  have ha1' : a < 1 := lt_of_le_of_ne haI.2 ha1
  have hb1' : b < 1 := lt_of_le_of_ne hbI.2 hb1
  have hc1' : c < 1 := lt_of_le_of_ne hcI.2 hc1
  by_cases hc2 : c ≤ 1/2
  · have e1 : tHalf b c = 0 := tHalf_eq_zero_of hb0' hb1' hc0' hc1' (Or.inr hc2)
    rw [e1, tHalf_zero_right ha]
    have hv := tHalf_mem_Icc ha hb
    have hle : tHalf a b ≤ a := by
      rcases tHalf_eq_zero_or_min a b with hh | hh
      · rw [hh]; exact haI.1
      · rw [hh]; exact min_le_left a b
    have hv1 : tHalf a b < 1 := lt_of_le_of_lt hle ha1'
    by_cases hv0 : tHalf a b = 0
    · rw [hv0, tHalf_zero_left hc]
    · have hvpos : 0 < tHalf a b :=
        lt_of_le_of_ne (Set.mem_Icc.mp hv).1 (fun h => hv0 h.symm)
      rw [tHalf_eq_zero_of hvpos hv1 hc0' hc1' (Or.inr hc2)]
  by_cases hb2 : b ≤ 1/2
  · have e1 : tHalf b c = 0 := tHalf_eq_zero_of hb0' hb1' hc0' hc1' (Or.inl hb2)
    have e2 : tHalf a b = 0 := tHalf_eq_zero_of ha0' ha1' hb0' hb1' (Or.inr hb2)
    rw [e1, tHalf_zero_right ha, e2, tHalf_zero_left hc]
  by_cases ha2 : a ≤ 1/2
  · have e2 : tHalf a b = 0 := tHalf_eq_zero_of ha0' ha1' hb0' hb1' (Or.inl ha2)
    rw [e2, tHalf_zero_left hc]
    have hw := tHalf_mem_Icc hb hc
    have hle : tHalf b c ≤ b := by
      rcases tHalf_eq_zero_or_min b c with hh | hh
      · rw [hh]; exact hbI.1
      · rw [hh]; exact min_le_left b c
    have hw1 : tHalf b c < 1 := lt_of_le_of_lt hle hb1'
    by_cases hw0 : tHalf b c = 0
    · rw [hw0, tHalf_zero_right ha]
    · have hwpos : 0 < tHalf b c :=
        lt_of_le_of_ne (Set.mem_Icc.mp hw).1 (fun h => hw0 h.symm)
      rw [tHalf_eq_zero_of ha0' ha1' hwpos hw1 (Or.inl ha2)]
  · have ha2' : (1/2 : ℝ) < a := lt_of_not_ge ha2
    have hb2' : (1/2 : ℝ) < b := lt_of_not_ge hb2
    have hc2' : (1/2 : ℝ) < c := lt_of_not_ge hc2
    have ebc : tHalf b c = min b c := by
      apply tHalf_eq_min_of_not
      rintro ⟨-, -, -, -, hdis⟩
      rcases hdis with h | h <;> linarith
    have eab : tHalf a b = min a b := by
      apply tHalf_eq_min_of_not
      rintro ⟨-, -, -, -, hdis⟩
      rcases hdis with h | h <;> linarith
    have e1 : tHalf a (min b c) = min a (min b c) := by
      apply tHalf_eq_min_of_not
      rintro ⟨-, -, -, -, hdis⟩
      have hm : (1/2 : ℝ) < min b c := lt_min hb2' hc2'
      rcases hdis with h | h <;> linarith
    have e2 : tHalf (min a b) c = min (min a b) c := by
      apply tHalf_eq_min_of_not
      rintro ⟨-, -, -, -, hdis⟩
      have hm : (1/2 : ℝ) < min a b := lt_min ha2' hb2'
      rcases hdis with h | h <;> linarith
    rw [ebc, e1, eab, e2, min_assoc]

theorem tHalf_homog : ∀ x y lam : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
    y ∈ Set.Icc (0 : ℝ) 1 → lam ∈ Set.Icc (0 : ℝ) 1 →
    tHalf (lam * x) (lam * y) = fHalf lam (tHalf x y) := by
  intro x y lam hx hy hlam
  obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
  obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
  obtain ⟨hl0, hl1⟩ := Set.mem_Icc.mp hlam
  have h01mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩
  have hminmem : min x y ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨le_min hx0 hy0, le_trans (min_le_left x y) hx1⟩
  rcases tHalf_cases (x := x) (y := y) with
    ⟨hx0', hx1', hy0', hy1', hdis, ht0⟩ | ⟨hcond, htmin⟩
  · rw [ht0]
    have hR : fHalf lam 0 = 0 := by
      show tHalf lam (lam * 0) = 0
      rw [mul_zero]
      exact tHalf_zero_right hlam
    rw [hR]
    by_cases hl0' : lam = 0
    · subst hl0'
      simp only [zero_mul]
      exact tHalf_zero_left h01mem
    · have hlpos : 0 < lam := lt_of_le_of_ne hl0 (fun h => hl0' h.symm)
      have h1 : lam * x < 1 := by
        calc lam * x ≤ 1 * x := mul_le_mul_of_nonneg_right hl1 hx0
        _ = x := one_mul x
        _ < 1 := hx1'
      have h2 : lam * y < 1 := by
        calc lam * y ≤ 1 * y := mul_le_mul_of_nonneg_right hl1 hy0
        _ = y := one_mul y
        _ < 1 := hy1'
      have hdis' : lam * x ≤ 1/2 ∨ lam * y ≤ 1/2 := by
        rcases hdis with hd | hd
        · exact Or.inl (calc lam * x ≤ 1 * x :=
            mul_le_mul_of_nonneg_right hl1 hx0
          _ = x := one_mul x
          _ ≤ 1/2 := hd)
        · exact Or.inr (calc lam * y ≤ 1 * y :=
            mul_le_mul_of_nonneg_right hl1 hy0
          _ = y := one_mul y
          _ ≤ 1/2 := hd)
      exact tHalf_eq_zero_of (mul_pos hlpos hx0') h1 (mul_pos hlpos hy0') h2 hdis'
  · rw [htmin]
    by_cases hxeq : x = 1
    · subst hxeq
      rw [min_eq_right hy1]
      show tHalf (lam * 1) (lam * y) = tHalf lam (lam * y)
      rw [mul_one]
    by_cases hyeq : y = 1
    · subst hyeq
      rw [min_eq_left hx1]
      show tHalf (lam * x) (lam * 1) = tHalf lam (lam * x)
      rw [mul_one, tHalf_comm (lam * x) lam]
    by_cases hx0eq : x = 0
    · subst hx0eq
      rw [min_eq_left hy0]
      show tHalf (lam * 0) (lam * y) = tHalf lam (lam * 0)
      rw [mul_zero, tHalf_zero_left (icc01_mul_mem hlam hy), tHalf_zero_right hlam]
    by_cases hy0eq : y = 0
    · subst hy0eq
      rw [min_eq_right hx0]
      show tHalf (lam * x) (lam * 0) = tHalf lam (lam * 0)
      rw [mul_zero, tHalf_zero_right (icc01_mul_mem hlam hx), tHalf_zero_right hlam]
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (fun h => hx0eq h.symm)
    have hxlt : x < 1 := lt_of_le_of_ne hx1 hxeq
    have hypos : 0 < y := lt_of_le_of_ne hy0 (fun h => hy0eq h.symm)
    have hylt : y < 1 := lt_of_le_of_ne hy1 hyeq
    have hxgt : (1/2 : ℝ) < x := by
      by_contra hgt
      exact hcond ⟨hxpos, hxlt, hypos, hylt, Or.inl (le_of_not_gt hgt)⟩
    have hygt : (1/2 : ℝ) < y := by
      by_contra hgt
      exact hcond ⟨hxpos, hxlt, hypos, hylt, Or.inr (le_of_not_gt hgt)⟩
    by_cases hl0' : lam = 0
    · subst hl0'
      show tHalf (0 * x) (0 * y) = tHalf 0 (0 * min x y)
      simp only [zero_mul]
    by_cases hl1' : lam = 1
    · subst hl1'
      show tHalf (1 * x) (1 * y) = tHalf 1 (1 * min x y)
      simp only [one_mul]
      rw [tHalf_one_left hminmem, htmin]
    have hlpos : 0 < lam := lt_of_le_of_ne hl0 (fun h => hl0' h.symm)
    have hllt : lam < 1 := lt_of_le_of_ne hl1 hl1'
    have htgt : (1/2 : ℝ) < min x y := lt_min hxgt hygt
    have ht1 : min x y ≤ 1 := le_trans (min_le_left x y) hx1
    have hlamt_pos : 0 < lam * min x y :=
      mul_pos hlpos (lt_trans (by norm_num) htgt)
    have hlamt_lt1 : lam * min x y < 1 := by
      calc lam * min x y ≤ 1 * min x y :=
        mul_le_mul_of_nonneg_right hl1 (le_min hx0 hy0)
      _ = min x y := one_mul (min x y)
      _ < 1 := lt_of_le_of_lt (min_le_left x y) hxlt
    have hlamx_lt1 : lam * x < 1 := by
      calc lam * x ≤ 1 * x := mul_le_mul_of_nonneg_right hl1 hx0
      _ = x := one_mul x
      _ < 1 := hxlt
    have hlamy_lt1 : lam * y < 1 := by
      calc lam * y ≤ 1 * y := mul_le_mul_of_nonneg_right hl1 hy0
      _ = y := one_mul y
      _ < 1 := hylt
    have hmin_mul : min (lam * x) (lam * y) = lam * min x y := by
      rcases le_total x y with hxy | hxy
      · rw [min_eq_left hxy,
          min_eq_left (mul_le_mul_of_nonneg_left hxy hl0)]
      · rw [min_eq_right hxy,
          min_eq_right (mul_le_mul_of_nonneg_left hxy hl0)]
    by_cases hle : lam * min x y ≤ 1/2
    · have eL : tHalf (lam * x) (lam * y) = 0 := by
        apply tHalf_eq_zero_of (mul_pos hlpos hxpos) hlamx_lt1
          (mul_pos hlpos hypos) hlamy_lt1
        rcases le_total x y with hxy | hxy
        · exact Or.inl (by rw [← min_eq_left hxy]; exact hle)
        · exact Or.inr (by rw [← min_eq_right hxy]; exact hle)
      have eR : fHalf lam (min x y) = 0 := by
        show tHalf lam (lam * min x y) = 0
        exact tHalf_eq_zero_of hlpos hllt hlamt_pos hlamt_lt1 (Or.inr hle)
      rw [eL, eR]
    · have hgt : (1/2 : ℝ) < lam * min x y := lt_of_not_ge hle
      have hnotL : ¬ (0 < lam * x ∧ lam * x < 1 ∧ 0 < lam * y ∧ lam * y < 1 ∧
          (lam * x ≤ 1/2 ∨ lam * y ≤ 1/2)) := by
        rintro ⟨-, -, -, -, hdis⟩
        rcases hdis with h | h
        · have hge : lam * min x y ≤ lam * x :=
            mul_le_mul_of_nonneg_left (min_le_left x y) hl0
          linarith
        · have hge : lam * min x y ≤ lam * y :=
            mul_le_mul_of_nonneg_left (min_le_right x y) hl0
          linarith
      have eL : tHalf (lam * x) (lam * y) = lam * min x y := by
        rw [tHalf_eq_min_of_not hnotL, hmin_mul]
      have hnotR : ¬ (0 < lam ∧ lam < 1 ∧ 0 < lam * min x y ∧
          lam * min x y < 1 ∧ (lam ≤ 1/2 ∨ lam * min x y ≤ 1/2)) := by
        rintro ⟨-, -, -, -, hdis⟩
        rcases hdis with h | h
        · have hge : lam * min x y ≤ lam := mul_le_of_le_one_right hl0 ht1
          linarith
        · linarith
      have eR : fHalf lam (min x y) = lam * min x y := by
        show tHalf lam (lam * min x y) = lam * min x y
        rw [tHalf_eq_min_of_not hnotR,
          min_eq_right (mul_le_of_le_one_right hl0 ht1)]
      rw [eL, eR]

theorem tHalf_gen : GenPseudoHomog tHalf fHalf := by
  unfold GenPseudoHomog IsTNorm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y hx hy
    exact tHalf_mem_Icc hx hy
  · intro x y _ _
    exact tHalf_comm x y
  · intro x y z hx hy hz
    exact tHalf_assoc hx hy hz
  · intro x y z hx hy hz hyz
    rw [tHalf_comm x y, tHalf_comm x z]
    exact tHalf_mono hy hz hx hyz
  · intro x hx
    exact tHalf_one_right hx
  · intro x y hx hy
    exact tHalf_mem_Icc hx (icc01_mul_mem hx hy)
  · exact tHalf_homog
/-- Theorem 3.1: characterization of general pseudo-homogeneous t-norms. -/
def claim_1 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F ↔
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = min x y) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y)) ∨
    (∃ β : ℝ, 0 < β ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → T x y = (max (x ^ β + y ^ β - 1) 0) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → T x y = 0)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → F x y = (max (x ^ β + (x * y) ^ β - 1) 0) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → F x y = 0))) ∨
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = x * y) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x ^ 2 * y)) ∨
    (∃ β : ℝ, β < 0 ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → T x y = (x ^ β + y ^ β - 1) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → T x y = 0)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → F x y = (x ^ β + (x * y) ^ β - 1) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → F x y = 0))) ∨
    (∃ c ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        ((0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = 0) ∧
        ((¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) ∨
            (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = min x y)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        ((0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) → F x y = 0) ∧
        ((¬ (0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1) ∨
            (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) → F x y = x * y))) ∨
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (x < 1 ∧ y < 1 → T x y = 0) ∧ (¬ (x < 1 ∧ y < 1) → T x y = min x y)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (x < 1 → F x y = 0) ∧ (x = 1 → F x y = y)))

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have h14 : (1/4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have h34 : (3/4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have h12 : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have hdisj := (h tHalf fHalf).mp tHalf_gen
  rcases hdisj with hb | hb | hb | hb | hb | hb
  · have hcontra := hb.1 (1/4) (1/4) h14 h14
    rw [tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num), min_self]
      at hcontra
    norm_num at hcontra
  · obtain ⟨β, hβ, hTp, -⟩ := hb
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hpos := (hTp (3/4) (3/4) h34 h34).1 (by norm_num) (by norm_num)
    rw [tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hpos
    have hu2 : (3/4 : ℝ) ^ β + (3/4 : ℝ) ^ β - 1 = 2 * (3/4 : ℝ) ^ β - 1 := by ring
    rw [hu2] at hpos
    have hupos : (0 : ℝ) < (3/4 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    have hult1 : (3/4 : ℝ) ^ β < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hβ
    by_cases h2u : 2 * (3/4 : ℝ) ^ β - 1 ≤ 0
    · rw [max_eq_right h2u, Real.zero_rpow (inv_ne_zero hβne)] at hpos
      norm_num at hpos
    · have h2upos : (0 : ℝ) < 2 * (3/4 : ℝ) ^ β - 1 := lt_of_not_ge h2u
      rw [max_eq_left h2upos.le] at hpos
      have hraise := congrArg (fun z : ℝ => z ^ β) hpos
      rw [← Real.rpow_mul h2upos.le, inv_mul_cancel₀ hβne, Real.rpow_one]
        at hraise
      linarith
  · have hcontra := hb.1 (1/4) (1/4) h14 h14
    rw [tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num)] at hcontra
    norm_num at hcontra
  · obtain ⟨β, hβ, hTp, -⟩ := hb
    have hβne : β ≠ 0 := ne_of_lt hβ
    have hpos := (hTp (3/4) (3/4) h34 h34).1 (by norm_num) (by norm_num)
    rw [tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hpos
    have hu2 : (3/4 : ℝ) ^ β + (3/4 : ℝ) ^ β - 1 = 2 * (3/4 : ℝ) ^ β - 1 := by ring
    rw [hu2] at hpos
    have hu1lt : (1 : ℝ) < (3/4 : ℝ) ^ β := by
      have h1 : ((3/4 : ℝ)⁻¹) ^ (-β) = (3/4 : ℝ) ^ β := by
        rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3/4),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3/4), inv_inv]
      rw [← h1]
      exact Real.one_lt_rpow (by norm_num) (by linarith)
    have h2upos : (0 : ℝ) < 2 * (3/4 : ℝ) ^ β - 1 := by linarith
    have hraise := congrArg (fun z : ℝ => z ^ β) hpos
    rw [← Real.rpow_mul h2upos.le, inv_mul_cancel₀ hβne, Real.rpow_one]
      at hraise
    linarith
  · obtain ⟨c, hc, hTp, -⟩ := hb
    obtain ⟨hc0, hc1⟩ := Set.mem_Ioo.mp hc
    by_cases hc2 : c ≤ 1/2
    · have hcontra := (hTp (1/2) (1/2) h12 h12).2
        (Or.inr ⟨hc2, by norm_num, hc2, by norm_num⟩)
      rw [tHalf_diag_zero (by norm_num) (by norm_num) (le_refl _), min_self]
        at hcontra
      norm_num at hcontra
    · have hcgt : (1/2 : ℝ) < c := lt_of_not_ge hc2
      set a : ℝ := (1/2 + c) / 2 with ha
      have ha0 : (0 : ℝ) < a := by rw [ha]; linarith
      have ha1 : a < 1 := by rw [ha]; linarith
      have hagt : (1/2 : ℝ) < a := by rw [ha]; linarith
      have haltc : a < c := by rw [ha]; linarith
      have haIcc : a ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨ha0.le, ha1.le⟩
      have hcontra := (hTp a a haIcc haIcc).1 ⟨ha0, ha1, ha0, ha1, by
        rintro ⟨h1, -, -, -⟩
        linarith⟩
      rw [tHalf_diag_self ha0 ha1 hagt] at hcontra
      linarith
  · have hcontra := (hb.1 (3/4) (3/4) h34 h34).1 ⟨by norm_num, by norm_num⟩
    rw [tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hcontra
    norm_num at hcontra
/-- Proposition 3.2: continuity of T and F are equivalent under general pseudo-homogeneity. -/
def claim_2 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F → (ContOnSq T ↔ ContOnSq F)

theorem prove_claim_2 : claim_2 := by
  intro T F hG
  unfold GenPseudoHomog at hG
  obtain ⟨hT, hFmap, hHom⟩ := hG
  unfold IsTNorm at hT
  obtain ⟨hTmap, hTcomm, hTassoc, hTmono, hTid⟩ := hT
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨by norm_num, le_refl 1⟩
  have hmem_mul : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      x * y ∈ Set.Icc 0 1 := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    refine Set.mem_Icc.mpr ⟨mul_nonneg hx0 hy0, ?_⟩
    calc x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 hx0
    _ = x := mul_one x
    _ ≤ 1 := hx1
  -- Forward formula: F λ z = T (λ*z) λ, from homogeneity with (z,1).
  have hFormulaF : ∀ lam z : ℝ, lam ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
      F lam z = T (lam * z) lam := by
    intro lam z hlam hz
    have h := hHom z 1 lam hz h11 hlam
    rw [hTid z hz, mul_one] at h
    exact h.symm
  -- Bounds for a t-norm: 0 ≤ T x y ≤ min x y.
  have hTle : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      0 ≤ T x y ∧ T x y ≤ min x y := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    have hle1 : T x y ≤ x := by
      calc T x y ≤ T x 1 := hTmono x y 1 hx hy h11 hy1
      _ = x := hTid x hx
    have hle2 : T x y ≤ y := by
      calc T x y = T y x := hTcomm x y hx hy
      _ ≤ T y 1 := hTmono y x 1 hy hx h11 hx1
      _ = y := hTid y hy
    exact ⟨(Set.mem_Icc.mp (hTmap x y hx hy)).1, le_min hle1 hle2⟩
  have hT00 : T 0 0 = 0 := by
    have h := hTle 0 0 h01 h01
    simp at h ⊢
    exact le_antisymm h.2 h.1
  -- Ratio min/max lies in [0,1].
  have hratio : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      min x y / max x y ∈ Set.Icc 0 1 := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    by_cases hm : max x y = 0
    · have hmin : min x y = 0 :=
        le_antisymm (by rw [← hm]; exact min_le_max) (le_min hx0 hy0)
      rw [hmin, hm]
      simp [h01]
    · have hm0 : (0 : ℝ) ≤ max x y := le_max_of_le_left hx0
      refine Set.mem_Icc.mpr ⟨div_nonneg (le_min hx0 hy0) hm0, ?_⟩
      exact div_le_one_of_le₀ min_le_max hm0
  -- Backward formula away from the origin:
  -- T x y = F (max x y) (min x y / max x y).
  have hFormulaT : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      max x y ≠ 0 → T x y = F (max x y) (min x y / max x y) := by
    intro x y hx hy hmne
    have hms : max x y * (min x y / max x y) = min x y := by
      field_simp
    have h := hHom (min x y / max x y) 1 (max x y) (hratio x y hx hy) h11
      (Set.mem_Icc.mpr ⟨le_max_of_le_left (Set.mem_Icc.mp hx).1,
        max_le (Set.mem_Icc.mp hx).2 (Set.mem_Icc.mp hy).2⟩)
    rw [hTid _ (hratio x y hx hy), mul_one, hms] at h
    have hxy : T x y = T (min x y) (max x y) := by
      rcases le_total x y with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle]
        exact hTcomm x y hx hy
    rw [hxy, h]
  constructor
  · -- T continuous → F continuous, via F(λ,t) = T(λt,λ).
    intro hTcont
    unfold ContOnSq at hTcont ⊢
    have hmap : Set.MapsTo (fun p : ℝ × ℝ => (p.1 * p.2, p.1))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      intro p hp
      exact ⟨hmem_mul p.1 p.2 hp.1 hp.2, hp.1⟩
    have hcontg : Continuous (fun p : ℝ × ℝ => (p.1 * p.2, p.1)) :=
      (continuous_fst.mul continuous_snd).prodMk continuous_fst
    have hcomp : ContinuousOn (fun p : ℝ × ℝ => T (p.1 * p.2) p.1)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hTcont.comp' hcontg.continuousOn hmap
    refine hcomp.congr (fun p hp => ?_)
    exact hFormulaF p.1 p.2 hp.1 hp.2
  · -- F continuous → T continuous.
    intro hFcont
    unfold ContOnSq at hFcont ⊢
    intro p0 hp0
    by_cases hm : max p0.1 p0.2 = 0
    · -- At the origin: squeeze by min.
      obtain ⟨hp01, hp02⟩ := Set.mem_Icc.mp hp0.1
      obtain ⟨hp02', hp021⟩ := Set.mem_Icc.mp hp0.2
      have e1 : p0.1 = 0 := le_antisymm (by rw [← hm]; exact le_max_left _ _) hp01
      have e2 : p0.2 = 0 := le_antisymm (by rw [← hm]; exact le_max_right _ _) hp02'
      have hp0eq : p0 = (0, 0) := Prod.ext e1 e2
      subst hp0eq
      rw [ContinuousWithinAt, hT00]
      have hmin : Tendsto (fun p : ℝ × ℝ => min p.1 p.2)
          (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] (0, 0)) (𝓝 0) := by
        have hc : Tendsto (fun p : ℝ × ℝ => min p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
          have h : Tendsto (fun p : ℝ × ℝ => min p.1 p.2) (𝓝 (0, 0))
              (𝓝 (min (0 : ℝ) 0)) :=
            (continuous_fst.min continuous_snd).continuousAt
          rwa [min_self] at h
        exact hc.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmin ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (hTle p.1 p.2 hp.1 hp.2).1
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (hTle p.1 p.2 hp.1 hp.2).2
    · -- Away from the origin: T = F ∘ φ.
      have hmaxIcc : max p0.1 p0.2 ∈ Set.Icc 0 1 :=
        Set.mem_Icc.mpr ⟨le_max_of_le_left (Set.mem_Icc.mp hp0.1).1,
          max_le (Set.mem_Icc.mp hp0.1).2 (Set.mem_Icc.mp hp0.2).2⟩
      have hφmap : Set.MapsTo
          (fun p : ℝ × ℝ => (max p.1 p.2, min p.1 p.2 / max p.1 p.2))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
        intro p hp
        exact ⟨Set.mem_Icc.mpr ⟨le_max_of_le_left (Set.mem_Icc.mp hp.1).1,
          max_le (Set.mem_Icc.mp hp.1).2 (Set.mem_Icc.mp hp.2).2⟩,
          hratio p.1 p.2 hp.1 hp.2⟩
      have hφcont : ContinuousAt
          (fun p : ℝ × ℝ => (max p.1 p.2, min p.1 p.2 / max p.1 p.2)) p0 :=
        ((continuous_fst.max continuous_snd).continuousAt).prodMk
          (((continuous_fst.min continuous_snd).continuousAt).div
            ((continuous_fst.max continuous_snd).continuousAt) hm)
      have hcomp0 : ContinuousWithinAt
          ((fun q : ℝ × ℝ => F q.1 q.2) ∘
            (fun p : ℝ × ℝ => (max p.1 p.2, min p.1 p.2 / max p.1 p.2)))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p0 :=
        ContinuousWithinAt.comp (hFcont _ (hφmap hp0))
          hφcont.continuousWithinAt hφmap
      refine hcomp0.congr_of_eventuallyEq ?_ ?_
      · have hev : ∀ᶠ p in 𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] p0,
            max p.1 p.2 ≠ 0 := by
          have hne := ((continuous_fst.max continuous_snd).continuousAt
            (x := p0)).eventually_ne hm
          exact hne.filter_mono nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hev] with p hp hpne
        exact hFormulaT p.1 p.2 hp.1 hp.2 hpne
      · exact hFormulaT p0.1 p0.2 hp0.1 hp0.2 hm

/-- Proposition 3.3: four characterizations of the case T is the minimum. -/
def claim_3 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F →
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = min x y) ↔
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y)) ∧
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y) ↔
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = F y x)) ∧
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = F y x) ↔
      (∀ x : ℝ, x ∈ Set.Icc 0 1 → F x 1 = x))

theorem prove_claim_3 : claim_3 := by
  intro T F hG
  unfold GenPseudoHomog at hG
  obtain ⟨hT, hFmap, hEq⟩ := hG
  unfold IsTNorm at hT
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

/-- Proposition 3.1: T and F determine each other uniquely. -/
def claim_4 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F →
    ((∀ F₁ F₂ : ℝ → ℝ → ℝ,
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F₁ x y ∈ Set.Icc 0 1) →
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F₂ x y ∈ Set.Icc 0 1) →
      (∀ x y lam : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → lam ∈ Set.Icc 0 1 →
        T (lam * x) (lam * y) = F₁ lam (T x y)) →
      (∀ x y lam : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → lam ∈ Set.Icc 0 1 →
        T (lam * x) (lam * y) = F₂ lam (T x y)) →
      ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F₁ x y = F₂ x y) ∧
    (∀ T₁ T₂ : ℝ → ℝ → ℝ,
      IsTNorm T₁ → IsTNorm T₂ →
      (∀ x y lam : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → lam ∈ Set.Icc 0 1 →
        T₁ (lam * x) (lam * y) = F lam (T₁ x y)) →
      (∀ x y lam : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → lam ∈ Set.Icc 0 1 →
        T₂ (lam * x) (lam * y) = F lam (T₂ x y)) →
      ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T₁ x y = T₂ x y))

theorem prove_claim_4 : claim_4 := by
  intro T F hG
  unfold GenPseudoHomog at hG
  obtain ⟨hT, -, hHom⟩ := hG
  unfold IsTNorm at hT
  obtain ⟨hTmap, hTcomm, -, hTmono, hTid⟩ := hT
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨by norm_num, le_refl 1⟩
  have hFform : ∀ (G : ℝ → ℝ → ℝ) (lam z : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      z ∈ Set.Icc (0 : ℝ) 1 →
      (∀ x y l : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        l ∈ Set.Icc (0 : ℝ) 1 → T (l * x) (l * y) = G l (T x y)) →
      G lam z = T (lam * z) lam := by
    intro G lam z hlam hz hEq
    have hh := hEq z 1 lam hz h11 hlam
    rw [hTid z hz, mul_one] at hh
    exact hh.symm
  have hS00 : ∀ S : ℝ → ℝ → ℝ,
      (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        S x y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x y z : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        z ∈ Set.Icc (0 : ℝ) 1 → y ≤ z → S x y ≤ S x z) →
      (∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 → S z 1 = z) → S 0 0 = 0 := by
    intro S hmap hmono hid
    apply le_antisymm
    · calc S 0 0 ≤ S 0 1 := hmono 0 0 1 h01 h01 h11 (by norm_num)
      _ = 0 := hid 0 h01
    · exact (Set.mem_Icc.mp (hmap 0 0 h01 h01)).1
  have hkey : ∀ S : ℝ → ℝ → ℝ,
      (∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 → S 1 z = z) →
      (∀ x y l : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        l ∈ Set.Icc (0 : ℝ) 1 → S (l * x) (l * y) = F l (S x y)) →
      ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≠ 0 →
        b ≤ a → S a b = F a (b / a) := by
    intro S hSid hSeq a b ha hb ha0 hba
    have ha0' : (0 : ℝ) < a :=
      lt_of_le_of_ne (Set.mem_Icc.mp ha).1 (fun hh => ha0 hh.symm)
    have hratio : b / a ∈ Set.Icc (0 : ℝ) 1 := by
      refine Set.mem_Icc.mpr ⟨div_nonneg (Set.mem_Icc.mp hb).1 ha0'.le, ?_⟩
      rw [div_le_one ha0']
      exact hba
    have hh := hSeq 1 (b / a) a h11 hratio ha
    rw [mul_one, mul_div_cancel₀ b ha0'.ne', hSid _ hratio] at hh
    exact hh
  constructor
  · intro F₁ F₂ _ _ h1 h2 x y hx hy
    rw [hFform F₁ x y hx hy h1, hFform F₂ x y hx hy h2]
  · intro T₁ T₂ hT1 hT2 h1 h2 x y hx hy
    have hT1b := hT1
    unfold IsTNorm at hT1b
    obtain ⟨h1map, h1comm, -, h1mono, h1id⟩ := hT1b
    have hT2b := hT2
    unfold IsTNorm at hT2b
    obtain ⟨h2map, h2comm, -, h2mono, h2id⟩ := hT2b
    have h1one : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 → T₁ 1 z = z := by
      intro z hz
      rw [h1comm 1 z h11 hz]
      exact h1id z hz
    have h2one : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 → T₂ 1 z = z := by
      intro z hz
      rw [h2comm 1 z h11 hz]
      exact h2id z hz
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · subst hy0
        rw [hS00 T₁ h1map h1mono h1id, hS00 T₂ h2map h2mono h2id]
      · rw [h1comm 0 y h01 hy, h2comm 0 y h01 hy,
          hkey T₁ h1one h1 y 0 hy h01 hy0 (Set.mem_Icc.mp hy).1,
          hkey T₂ h2one h2 y 0 hy h01 hy0 (Set.mem_Icc.mp hy).1]
    · rcases le_total x y with hle | hle
      · have hy0ne : y ≠ 0 := by
          intro hy0
          apply hx0
          have hxle0 : x ≤ 0 := by rw [hy0] at hle; exact hle
          exact le_antisymm hxle0 (Set.mem_Icc.mp hx).1
        rw [h1comm x y hx hy, h2comm x y hx hy,
          hkey T₁ h1one h1 y x hy hx hy0ne hle,
          hkey T₂ h2one h2 y x hy hx hy0ne hle]
      · rw [hkey T₁ h1one h1 x y hx hy hx0 hle,
          hkey T₂ h2one h2 x y hx hy hx0 hle]

/-- Proposition 3.4: left-continuity of the diagonal versus continuity. -/
def claim_5 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F →
    ((∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun x => T x x) (𝓝[<] x) (𝓝 (T x x))) ↔
    ContinuousOn (fun x => T x x) (Set.Ioo (0 : ℝ) 1))

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have hleft : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun x => tHalf x x) (𝓝[<] x) (𝓝 (tHalf x x)) := by
    intro x0 hx0
    obtain ⟨hx00, hx01⟩ := hx0
    by_cases hle : x0 ≤ 1/2
    · rw [tHalf_diag_zero hx00 hx01 hle]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx00),
        self_mem_nhdsWithin] with x hxgt hxlt
      have hxgt' : (0 : ℝ) < x := hxgt
      have hxlt' : x < x0 := hxlt
      exact (tHalf_diag_zero hxgt' (lt_trans hxlt' hx01)
        (le_trans hxlt'.le hle)).symm
    · have hgt : (1/2 : ℝ) < x0 := lt_of_not_ge hle
      rw [tHalf_diag_self hx00 hx01 hgt]
      refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt),
        self_mem_nhdsWithin] with x hxgt hxlt
      have hxgt' : (1/2 : ℝ) < x := hxgt
      have hxlt' : x < x0 := hxlt
      exact (tHalf_diag_self (by linarith) (lt_trans hxlt' hx01) hxgt').symm
  have hcont : ContinuousOn (fun x => tHalf x x) (Set.Ioo (0 : ℝ) 1) :=
    (h tHalf fHalf tHalf_gen).mp hleft
  have hlim0 : Tendsto (fun x => tHalf x x) (𝓝[>] (1/2 : ℝ)) (𝓝 0) := by
    have hc := hcont.continuousAt (Ioo_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)
      (show (1/2 : ℝ) < 1 by norm_num))
    have hc' : Tendsto (fun x => tHalf x x) (𝓝 (1/2 : ℝ))
        (𝓝 (tHalf (1/2) (1/2))) := hc
    rw [tHalf_diag_zero (by norm_num) (by norm_num) (le_refl _)] at hc'
    exact hc'.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun x => tHalf x x) (𝓝[>] (1/2 : ℝ)) (𝓝 (1/2 : ℝ)) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))] with x hxgt hxlt
    have hxgt' : (1/2 : ℝ) < x := hxgt
    have hxlt' : x < 1 := hxlt
    exact (tHalf_diag_self (by linarith) hxlt' hxgt').symm
  have heq := tendsto_nhds_unique hlim1 hlim0
  norm_num at heq

/-- Proposition 3.5: consequences of a maximal right limit of the diagonal. -/
def claim_6 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F → ∀ x0 : ℝ,
    x0 ∈ Set.Ioo (0 : ℝ) 1 →
    Tendsto (fun x => T x x) (𝓝[>] x0) (𝓝 x0) →
    ((∀ x : ℝ, x ∈ Set.Ioo x0 1 → T x x = x) ∧
    (∀ x y : ℝ, x ∈ Set.Ioc x0 1 → y ∈ Set.Ioc x0 1 → T x y = min x y) ∧
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = min x y) ∨
     (T x0 x0 = x0 ∧ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        ((0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = 0) ∧
        ((¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) ∨
            (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = min x y))))

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have h14 : (1/4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have h12 : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have hmem34 : (3/4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩
  have hlim : Tendsto (fun x => tHalf x x) (𝓝[>] (3/4 : ℝ)) (𝓝 (3/4 : ℝ)) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show (1/2 : ℝ) < 3/4 by norm_num)),
      mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (3/4 : ℝ) < 1 by norm_num))]
      with x hxself hxgt hxlt
    have hxgt' : (1/2 : ℝ) < x := hxgt
    have hxlt' : x < 1 := hxlt
    exact (tHalf_diag_self (by linarith) hxlt' hxgt').symm
  obtain ⟨-, -, hiii⟩ := h tHalf fHalf tHalf_gen (3/4) hmem34 hlim
  rcases hiii with hmin | ⟨-, c, hc, hform⟩
  · have hcontra := hmin (1/4) (1/4) h14 h14
    rw [tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num), min_self]
      at hcontra
    norm_num at hcontra
  · obtain ⟨hc0, hc1⟩ := Set.mem_Ioo.mp hc
    by_cases hc2 : c ≤ 1/2
    · have hcontra := (hform (1/2) (1/2) h12 h12).2
        (Or.inr ⟨hc2, by norm_num, hc2, by norm_num⟩)
      rw [tHalf_diag_zero (by norm_num) (by norm_num) (le_refl _), min_self]
        at hcontra
      norm_num at hcontra
    · have hcgt : (1/2 : ℝ) < c := lt_of_not_ge hc2
      set a : ℝ := (1/2 + c) / 2 with ha
      have ha0 : (0 : ℝ) < a := by rw [ha]; linarith
      have ha1 : a < 1 := by rw [ha]; linarith
      have hagt : (1/2 : ℝ) < a := by rw [ha]; linarith
      have haltc : a < c := by rw [ha]; linarith
      have haIcc : a ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨ha0.le, ha1.le⟩
      have hcontra := (hform a a haIcc haIcc).1 ⟨ha0, ha1, ha0, ha1, by
        rintro ⟨h1, -, -, -⟩
        linarith⟩
      rw [tHalf_diag_self ha0 ha1 hagt] at hcontra
      linarith

/-- Proposition 3.6: the left limit of the diagonal at one is zero or one. -/
def claim_7 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F →
    (Tendsto (fun x => T x x) (𝓝[<] (1 : ℝ)) (𝓝 1) ∨
     Tendsto (fun x => T x x) (𝓝[<] (1 : ℝ)) (𝓝 0))

/-- Proposition 3.9: continuous case with strict diagonal inequality. -/
def claim_8 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ,
    ((ContOnSq T ∧ (∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → T x x < x) ∧
      GenPseudoHomog T F) ↔
    (((∃ β : ℝ, 0 < β ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → T x y = (max (x ^ β + y ^ β - 1) 0) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → T x y = 0)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → F x y = (max (x ^ β + (x * y) ^ β - 1) 0) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → F x y = 0))) ∨
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = x * y) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x ^ 2 * y)) ∨
    (∃ β : ℝ, β < 0 ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → T x y = (x ^ β + y ^ β - 1) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → T x y = 0)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → F x y = (x ^ β + (x * y) ^ β - 1) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → F x y = 0))))))

end Audit.A2587
