import Audit.A7347

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8667

open Audit.A7347 Filter Topology
private lemma shift25 (n : ℕ) (x : ℝ) : expo (n + x) = expo x := by
  unfold expo
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + (x : ℂ)) =
    n * (2 * (Real.pi : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma ez25 : expo 0 = 1 := by simp [expo]
private lemma eh25 : expo (1/2) = -1 := by
  unfold expo
  push_cast
  convert Complex.exp_pi_mul_I using 2
  ring
private lemma eq25 : expo (1/4) = Complex.I := by
  unfold expo
  push_cast
  convert Complex.exp_pi_div_two_mul_I using 2
  ring
private lemma en25 : expo (-1/4) = -Complex.I := by
  unfold expo
  push_cast
  convert Complex.exp_neg_pi_div_two_mul_I using 2
  ring

lemma phase25 (n : ℕ) : 2 * (expo ((1 / 4 : ℝ) * (n : ℝ)^3)).re =
    1 + (expo ((1 / 2 : ℝ) * (n : ℝ)^3)).re := by
  have hp : ∀ (k : ℕ) (t : ℝ), (1/4 : ℝ)*n^3 = k + t →
      (2 * (expo ((1 / 4 : ℝ) * (n : ℝ)^3)).re =
        1 + (expo ((1 / 2 : ℝ) * (n : ℝ)^3)).re ↔
      2 * (expo t).re = 1 + (expo (2*t)).re) := by
    intro k t h
    rw [show (1/2 : ℝ)*n^3 = ((2*k : ℕ) : ℝ) + 2*t by
          push_cast; rw [← mul_add, ← h]; ring, h, shift25, shift25]
  let m := n / 4
  have hs : n = 2*(n/2) ∨ n = 4*m+1 ∨ n = 4*m+3 := by unfold m; omega
  rcases hs with h|h|h
  · apply (hp (2*(n/2)^3) 0 (by
      conv_lhs => rw [h]
      push_cast
      ring)).mpr
    norm_num [ez25]
  · apply (hp (16*m^3 + 12*m^2 + 3*m) (1/4) (by rw [h]; push_cast; ring)).mpr
    rw [show (2:ℝ)*(1/4) = 1/2 by norm_num, eq25, eh25]
    norm_num
  · apply (hp (16*m^3 + 36*m^2 + 27*m + 7) (-1/4) (by rw [h]; push_cast; ring)).mpr
    rw [show (2:ℝ)*(-1/4) = -1/2 by norm_num, en25]
    have hn : expo (-1/2) = -1 := by
      rw [← shift25 1, show ((1:ℕ):ℝ) + -1/2 = 1/2 by norm_num, eh25]
    rw [hn]
    norm_num

lemma cgOne25 : congSum 3 0 1 = 1 := by
  simp [congSum, ez25]

lemma cgTwo25 : congSum 3 1 2 = 0 := by
  have he : expo 4 = 1 := by simpa using (shift25 4 0).trans ez25
  unfold congSum
  rw [show Finset.Icc 1 2 = ({1,2} : Finset ℕ) by decide]
  norm_num [he, eh25]

lemma cgFour25 : congSum 3 1 4 = 2 := by
  have he : expo 2 = 1 := by simpa using (shift25 2 0).trans ez25
  have hf : expo 16 = 1 := by simpa using (shift25 16 0).trans ez25
  have hg : expo (27/4) = -Complex.I := by
    rw [show (27:ℝ)/4 = ((7:ℕ):ℝ) + -1/4 by norm_num, shift25, en25]
  unfold congSum
  rw [show Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
  norm_num [he, hf, hg, eq25]
  ring

open Filter in
lemma grow25 (x₀ C : ℝ) : ∃ x : ℝ, x₀ ≤ x ∧ 1 < x ∧ ∀ q : ℕ, 1 ≤ q → q ≤ 4 →
    (q : ℝ) ≤ Real.log (x*q) ∧ C * (x/2) * (Real.log (x*q)) ^ (-(1:ℝ)) < (x/2)/8 ∧
    x/2 ≥ x ^ ((5:ℝ)/8) * (Real.log (x*q)) ^ ((3/2:ℝ)*1+(1/4:ℝ)*1+18) := by
  let r : ℝ := (3/2:ℝ)*1+(1/4:ℝ)*1+18
  obtain ⟨X,hX⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop r (by norm_num : (0 : ℝ) < 3/8)).bound
      (by norm_num : (0 : ℝ) < 1/8))
  obtain ⟨x,h₀,h₁,h₂,h₃⟩ := ((eventually_ge_atTop x₀).and
    ((eventually_gt_atTop (1:ℝ)).and ((eventually_ge_atTop X).and
      (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max 4 (8*C))))))).exists
  refine ⟨x,h₀,h₁,?_⟩
  intro q hq h4
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq4 : (q:ℝ) ≤ 4 := by exact_mod_cast h4
  have hx : 0 < x := by linarith
  have hy : x ≤ x*q := le_mul_of_one_le_right hx.le hq1
  have hl : max 4 (8*C) < Real.log (x*q) := lt_of_lt_of_le h₃ (Real.log_le_log hx hy)
  have hl4 := (le_max_left _ _).trans_lt hl
  have hlC := (le_max_right _ _).trans_lt hl
  have hp : 0 < Real.log (x*q) := by linarith
  refine ⟨hq4.trans hl4.le,?_,?_⟩
  · rw [Real.rpow_neg hp.le, Real.rpow_one, ← div_eq_mul_inv, div_lt_iff₀ hp]
    linarith [mul_lt_mul_of_pos_left hlC hx]
  · have h := hX (x*q) (h₂.trans hy)
    change ‖Real.log (x*q) ^ r‖ ≤ (1:ℝ)/8 * ‖(x*q) ^ ((3:ℝ)/8)‖ at h
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.mul_rpow hx.le (by positivity)] at h
    have hq' : (q:ℝ)^((3:ℝ)/8) ≤ 4 := by
      calc
        _ ≤ (q:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
        _ ≤ 4 := by rwa [Real.rpow_one]
    have bound : Real.log (x*q) ^ r ≤ x ^ ((3:ℝ)/8) / 2 := by
      linarith [mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ x ^ ((3:ℝ)/8))]
    have hh := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ x ^ ((5:ℝ)/8))
    rw [← mul_div_assoc, ← Real.rpow_add hx, show (5:ℝ)/8+3/8=1 by norm_num,
      Real.rpow_one] at hh
    exact hh

lemma relation25 (x y : ℝ) :
    2 * (sumS 3 (1/4) x y).re = (sumS 3 0 x y).re + (sumS 3 (1/2) x y).re := by
  unfold sumS
  rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have hz : expo 0 = 1 := by simp [expo]
  simp only [zero_mul, hz, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero]
  linear_combination (ArithmeticFunction.vonMangoldt n) * phase25 n

-- Compare three simultaneous major arc estimates at y = x/2.
theorem solution : ¬ Audit.A7347.claim_1 := by
  intro h
  obtain ⟨x₀,C,_,_,H⟩ := h 3 le_rfl 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨x,hx,hx1,hq⟩ := grow25 x₀ C
  let y := x / 2
  have xp : 0 < x := by linarith
  have yp : 0 < y := half_pos xp
  have hi : integralTerm 3 0 x y = (y:ℂ) := by
    simp [integralTerm, expo, intervalIntegral.integral_const, Complex.real_smul]
  have bound (a q : ℕ) (h1 : 1 ≤ q) (h4 : q ≤ 4) (hc : Nat.Coprime a q) :
      |(sumS 3 (a / (q:ℝ)) x y - (Nat.totient q : ℂ)⁻¹ * congSum 3 a q * (y:ℂ)).re| < y/8 := by
    obtain ⟨hl,hs,hy⟩ := hq q h1 h4
    have hlog : (q:ℝ) ≤ Lparam x q ^ (1:ℝ) := by rw [Real.rpow_one]; exact hl
    have hpos : 0 < Lparam x q := lt_of_lt_of_le (by exact_mod_cast (show 0 < q by omega)) hl
    have hz : |(0:ℝ)| ≤ 1 / ((q:ℝ) * tauParam 3 1 x y q) := by
      rw [abs_zero]
      unfold tauParam
      positivity
    have hv := (H x hx y a q h1 hc hlog 0 hz).1 (by positivity) hy
    rw [add_zero,hi] at hv
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (lt_of_le_of_lt hv hs)
  have h₁ := bound 0 1 (by decide) (by decide) (by decide)
  have h₂ := bound 1 2 (by decide) (by decide) (by decide)
  have h₄ := bound 1 4 (by decide) (by decide) (by decide)
  rw [cgOne25, Nat.totient_one] at h₁
  rw [cgTwo25] at h₂
  rw [cgFour25, show Nat.totient 4 = 2 by decide] at h₄
  have inv2 : (2:ℂ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  norm_num [inv2] at h₁ h₂ h₄
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).2, (abs_lt.mp h₄).1, relation25 x y]

end Sub.S8667
