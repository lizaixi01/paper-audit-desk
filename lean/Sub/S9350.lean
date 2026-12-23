import Mathlib
import Audit.A7540

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9350

open Audit.A7540

theorem auxPowProd {p t : ℝ} (hp : 2 < p) (hp3 : p < 3) (ht : 0 < t)
    (c : ℝ) (hc : 0 < c) :
    ((c * t) ^ 2) ^ (3 - p) * ((c * t) ^ 3) ^ (p - 2) = (c * t) ^ p := by
  have hct : 0 < c * t := mul_pos hc ht
  rw [show ((c * t) ^ 2 : ℝ) = (c * t) ^ (2 : ℝ) by
    rw [Real.rpow_two]]
  rw [show ((c * t) ^ 3 : ℝ) = (c * t) ^ (3 : ℝ) by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  rw [← Real.rpow_mul hct.le, ← Real.rpow_mul hct.le,
    ← Real.rpow_add hct]
  congr 1
  ring

theorem auxPowBoundA {p t : ℝ} (hp : 2 < p) (hp3 : p < 3)
    (h2p : (2 : ℝ) ^ p = 6) (ht : 0 ≤ t) :
    t ^ p ≤ ((3 - p) * (2 * t) ^ 2 + (p - 2) * (2 * t) ^ 3) / 6 := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 3 - p) (w₂ := p - 2) (p₁ := (2 * t) ^ 2) (p₂ := (2 * t) ^ 3)
      (by linarith) (by linarith) (by positivity) (by positivity) (by ring)
    have hprod := auxPowProd hp hp3 h 2 (by norm_num)
    rw [Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) h.le (z := p), h2p] at hprod
    rw [hprod] at hamgm
    linarith

theorem auxPowBoundB {p t : ℝ} (hp : 2 < p) (hp3 : p < 3)
    (ht : 0 ≤ t) :
    t ^ p ≤ (3 - p) * t ^ 2 + (p - 2) * t ^ 3 := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 3 - p) (w₂ := p - 2) (p₁ := t ^ 2) (p₂ := t ^ 3)
      (by linarith) (by linarith) (by positivity) (by positivity) (by ring)
    have hprod : (t ^ 2) ^ (3 - p) * (t ^ 3) ^ (p - 2) = t ^ p := by
      have h1 := auxPowProd hp hp3 h 1 (by norm_num)
      simpa using h1
    rw [hprod] at hamgm
    exact hamgm

theorem prove_claim_5 : Audit.A7540.claim_5 := by
  intro x y hx hy
  set p := energyP with hp_def
  set q := p / 2 with hq_def
  have h2p : (2 : ℝ) ^ p = 6 := by
    have hlogb : p = Real.logb 2 6 := rfl
    rw [hlogb]
    exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hp25 : 5 / 2 < p := by
    by_contra h
    push_neg at h
    have hle : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    rw [h2p] at hle
    have hsq : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = 32 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [hle, hsq, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
      (5 / 2 : ℝ)]
  have hp135 : p < 13 / 5 := by
    by_contra h
    push_neg at h
    have hle : (2 : ℝ) ^ (13 / 5 : ℝ) ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    rw [h2p] at hle
    have hpow : ((2 : ℝ) ^ (13 / 5 : ℝ)) ^ 5 = 8192 := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (13 / 5 : ℝ) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h5 := pow_le_pow_left₀ hpos.le hle 5
    rw [hpow] at h5
    norm_num at h5
  have hp2 : 2 < p := by linarith
  have hp3 : p < 3 := by linarith
  have hq1 : 1 < q := by linarith
  have h4q : (4 : ℝ) ^ q = 6 := by
    have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      norm_num
    rw [h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : (2 : ℝ) * q = p := by ring
    rw [this]
    exact h2p
  set c : ℝ := (1 / 2) ^ q with hc_def
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_bound : c < 5 / 12 := by
    have h2q_sq : ((2 : ℝ) ^ q) ^ 2 = 6 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqp : q * ((2 : ℕ) : ℝ) = p := by push_cast; ring
      rw [hqp]
      exact h2p
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
    have h2q_gt : 12 / 5 < (2 : ℝ) ^ q := by nlinarith
    have hc_eq : c = 1 / (2 : ℝ) ^ q := by
      rw [hc_def, Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
    rw [hc_eq]
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 12 / 5) h2q_gt
    norm_num at h ⊢
    linarith
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    rw [hx0, hy0]
    simp [Real.zero_rpow (by linarith : p ≠ 0),
      Real.zero_rpow (by linarith : q ≠ 0)]
  · have hsxy : 0 < x + y :=
      lt_of_le_of_ne (add_nonneg hx hy) (fun h0 => hxy h0.symm)
    set s : ℝ := ((x - y) / (x + y)) ^ 2 with hs_def
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      rw [hs_def, div_pow, div_le_one (by positivity)]
      nlinarith [mul_nonneg hx hy]
    set X : ℝ := x / (x + y) with hX_def
    set Y : ℝ := y / (x + y) with hY_def
    have hX0 : 0 ≤ X := div_nonneg hx hsxy.le
    have hY0 : 0 ≤ Y := div_nonneg hy hsxy.le
    have hXY : X + Y = 1 := by
      rw [hX_def, hY_def, ← add_div, div_self (ne_of_gt hsxy)]
    have hdiff : (X - Y) ^ 2 = s := by
      rw [hX_def, hY_def, hs_def]
      congr 1
      field_simp
    have hsq : X ^ 2 + Y ^ 2 = (1 + s) / 2 := by
      have h : X ^ 2 + Y ^ 2 = ((X + Y) ^ 2 + (X - Y) ^ 2) / 2 := by ring
      rw [hXY, hdiff] at h
      linarith
    have hprodXY : X * Y = (1 - s) / 4 := by
      have h : 4 * (X * Y) = (X + Y) ^ 2 - (X - Y) ^ 2 := by ring
      rw [hXY, hdiff] at h
      linarith
    have hcu : X ^ 3 + Y ^ 3 = (1 + 3 * s) / 4 := by
      have h : X ^ 3 + Y ^ 3 = (X + Y) ^ 3 - 3 * (X * Y) * (X + Y) := by ring
      rw [hXY, hprodXY] at h
      linarith
    have hconv : ConvexOn ℝ (Set.Ici 0) (fun u : ℝ => u ^ q) :=
      convexOn_rpow hq1.le
    have hchord1 : s ≤ 1 / 2 → (1 - s) ^ q ≤ 1 - 2 * (1 - c) * s := by
      intro hs
      have h := hconv.2 (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show (0 : ℝ) ≤ 2 * s by linarith)
        (show (0 : ℝ) ≤ 1 - 2 * s by linarith) (by ring)
      simp only [smul_eq_mul, Real.one_rpow] at h
      have heq : 2 * s * (1 / 2) + (1 - 2 * s) * 1 = 1 - s := by ring
      rw [heq] at h
      have hc_eq : ((1 / 2 : ℝ)) ^ q = c := rfl
      rw [hc_eq] at h
      linarith
    have hchord2 : 1 / 2 ≤ s → (1 - s) ^ q ≤ 2 * c * (1 - s) := by
      intro hs
      have h := hconv.2 (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show (0 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show (0 : ℝ) ≤ 2 - 2 * s by linarith)
        (show (0 : ℝ) ≤ 2 * s - 1 by linarith) (by ring)
      simp only [smul_eq_mul, Real.zero_rpow (by linarith : q ≠ 0),
        mul_zero, add_zero] at h
      have heq : (2 - 2 * s) * (1 / 2) = 1 - s := by ring
      rw [heq] at h
      have hc_eq : ((1 / 2 : ℝ)) ^ q = c := rfl
      rw [hc_eq] at h
      linarith
    have hmain : X ^ p + Y ^ p + (2 / 3) * (1 - s) ^ q ≤ 1 := by
      by_cases hs : s ≤ 1 / 2
      · have hA1 := auxPowBoundA hp2 hp3 h2p hX0
        have hA2 := auxPowBoundA hp2 hp3 h2p hY0
        have hsum2 : (2 * X) ^ 2 + (2 * Y) ^ 2 = 2 + 2 * s := by
          nlinarith [hsq]
        have hsum3 : (2 * X) ^ 3 + (2 * Y) ^ 3 = 2 + 6 * s := by
          nlinarith [hcu]
        have hch := hchord1 hs
        have hcoeff : 4 * c ≤ 7 - 2 * p := by linarith
        nlinarith [hA1, hA2, hch, mul_nonneg hs0
          (show (0 : ℝ) ≤ 7 - 2 * p - 4 * c by linarith)]
      · push_neg at hs
        have hB1 := auxPowBoundB hp2 hp3 hX0
        have hB2 := auxPowBoundB hp2 hp3 hY0
        have hch := hchord2 hs.le
        have hcoeff : 16 * c ≤ 3 * p := by linarith
        nlinarith [hB1, hB2, hch, mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith)
          (show (0 : ℝ) ≤ 3 * p - 16 * c by linarith)]
    have hscale_pos : (0 : ℝ) < (x + y) ^ p :=
      Real.rpow_pos_of_pos hsxy _
    have hscale : (x + y) ^ p * (X ^ p + Y ^ p + (2 / 3) * (1 - s) ^ q) =
        x ^ p + 4 * (x * y) ^ q + y ^ p := by
      have hXp : (x + y) ^ p * X ^ p = x ^ p := by
        rw [hX_def, Real.div_rpow hx hsxy.le]
        field_simp
      have hYp : (x + y) ^ p * Y ^ p = y ^ p := by
        rw [hY_def, Real.div_rpow hy hsxy.le]
        field_simp
      have h1s : 1 - s = 4 * (x * y) / (x + y) ^ 2 := by
        rw [hs_def]
        field_simp
        ring
      have hterm : (x + y) ^ p * ((2 / 3) * (1 - s) ^ q) = 4 * (x * y) ^ q := by
        rw [h1s, Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (show (0 : ℝ) ≤ 4 by norm_num) (mul_nonneg hx hy) (z := q), h4q]
        have hpow : ((x + y) ^ 2 : ℝ) ^ q = (x + y) ^ p := by
          rw [show ((x + y) ^ 2 : ℝ) = (x + y) ^ (2 : ℝ) by
            rw [Real.rpow_two]]
          rw [← Real.rpow_mul hsxy.le]
          congr 1
          ring
        rw [hpow]
        field_simp
        ring
      have hdist : (x + y) ^ p * (X ^ p + Y ^ p + (2 / 3) * (1 - s) ^ q) =
          (x + y) ^ p * X ^ p + (x + y) ^ p * Y ^ p +
            (x + y) ^ p * ((2 / 3) * (1 - s) ^ q) := by ring
      rw [hdist, hXp, hYp, hterm]
      ring
    have hle : (x + y) ^ p * (X ^ p + Y ^ p + (2 / 3) * (1 - s) ^ q) ≤
        (x + y) ^ p * 1 :=
      mul_le_mul_of_nonneg_left hmain hscale_pos.le
    rw [hscale] at hle
    simp at hle
    exact hle

end Sub.S9350
