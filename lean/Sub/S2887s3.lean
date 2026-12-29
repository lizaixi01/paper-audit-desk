import Mathlib
import Audit.A2887
import Audit.A2887s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2887s3

open Filter Asymptotics Topology

private theorem expandPower (u : ℂ) (n : ℕ) :
    1 + ‖u^n - 1‖ ≤ (1 + ‖u - 1‖)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b : ‖u^n‖ ≤ 1 + ‖u^n - 1‖ := by
      simpa [add_comm] using norm_add_le (u^n - 1) 1
    have e : u^(n+1) - 1 = u^n - 1 + u^n * (u-1) := by ring
    rw [e,pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    have v := norm_add_le (u^n - 1) (u^n * (u-1))
    rw [norm_mul] at v
    nlinarith [mul_le_mul_of_nonneg_right b (norm_nonneg (u-1))]

private theorem residual (w : ℂ) (h : ‖w‖ ≤ 1) :
    ‖(1+w) / Complex.exp w - 1‖ ≤ 3 * ‖w‖^2 := by
  have he : (1+w)/Complex.exp w - 1 = -(Complex.exp w - 1 - w)*Complex.exp (-w) := by
    rw [Complex.exp_neg]
    field_simp
    ring
  rw [he,norm_mul,norm_neg,mul_comm]
  have hb := Complex.norm_exp_le_exp_norm (-w)
  rw [norm_neg] at hb
  exact mul_le_mul (hb.trans ((Real.exp_le_exp.mpr h).trans Real.exp_one_lt_three.le))
    (Complex.norm_exp_sub_one_sub_id_le h) (norm_nonneg _) (by norm_num)

private theorem dominateUnit (w : ℂ) (s : ℝ) (e : ‖w‖ = s) (h : s < 1/4) :
    (1+‖(1+w)/Complex.exp w - 1‖) * (1-4*s) ≤ Real.exp (-4*s) := by
  have hr := residual w (by linarith)
  rw [e] at hr
  have hs := norm_nonneg w
  have bound : 1 - 2*s ≤ Real.exp (-2*s) := by linarith [Real.add_one_le_exp (-2*s)]
  rw [show -4*s = -2*s + -2*s by ring,Real.exp_add]
  apply le_trans _ (mul_self_le_mul_self (by linarith) bound)
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_right hr 1) (by linarith : 0 ≤ 1-4*s))
  nlinarith [mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ s)]
  
private noncomputable def realErr (n : ℕ) (y : ℝ) : ℝ :=
  (1 + y / (n : ℝ)) ^ n / Real.exp y - 1

private noncomputable def cErr (n : ℕ) (z : ℂ) : ℂ :=
  (1 + z / (n : ℂ)) ^ n / Complex.exp z - 1

private theorem together (n : ℕ) (hn : 0 < n) (z : ℂ)
    (small : ‖z‖ / n < 1/4) :
    (1 + ‖cErr n z‖) * (realErr n (-4 * ‖z‖) + 1) ≤ 1 := by
  let w := z / n
  let s := ‖z‖ / n
  let u := (1+w)/Complex.exp w
  have sw : ‖w‖ = s := by simp [w,s]
  have hw : (n:ℂ) * w = z := by
    unfold w
    exact mul_div_cancel₀ z (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)
  have hs : (n:ℝ) * (-4*s) = -4*‖z‖ := by
    unfold s
    field_simp
  have hu : cErr n z = u^n - 1 := by
    unfold u
    rw [div_pow,← Complex.exp_nat_mul,hw]
    rfl
  have he : realErr n (-4*‖z‖) + 1 = (1-4*s)^n / Real.exp (-4*‖z‖) := by
    unfold realErr
    rw [sub_add_cancel,show (1:ℝ) + -4*‖z‖ / n = 1 - 4*s by unfold s; ring]
  have hy : 0 ≤ 1-4*s := by change s < 1/4 at small; linarith
  have cmp := pow_le_pow_left₀
    (mul_nonneg (by positivity) hy) (dominateUnit w s sw small) n
  rw [mul_pow,← Real.exp_nat_mul,hs] at cmp
  rw [hu,he,← mul_div_assoc, div_le_iff₀ (Real.exp_pos _),one_mul]
  exact (mul_le_mul_of_nonneg_right (expandPower u n) (pow_nonneg hy n)).trans cmp

private theorem compareErr (n : ℕ) (hn : 0 < n) (z : ℂ) (small : ‖z‖ / n < 1/4)
    (near : -(1/2:ℝ) < realErr n (-4 * ‖z‖)) :
    ‖cErr n z‖ ≤ 2 * ‖realErr n (-4 * ‖z‖)‖ := by
  have h := together n hn z small
  rw [Real.norm_eq_abs]
  nlinarith [neg_le_abs (realErr n (-4 * ‖z‖)), norm_nonneg (cErr n z)]

private theorem goesSmall {ε : ℝ} (he : 0 < ε) (x : ℕ → ℂ)
    (hx : x =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1:ℝ)/2 - ε)) :
    Tendsto (fun n : ℕ => ‖x n‖ / (n:ℝ)) atTop (𝓝 0) := by
  have z : (fun n : ℕ => ‖x n‖ / (n:ℝ)) =O[atTop]
      fun n : ℕ => (n:ℝ)^(-(1/2 + ε)) := by
    obtain ⟨C,hC⟩ := isBigO_iff.mp hx.norm_left
    apply IsBigO.of_bound C
    filter_upwards [hC,eventually_gt_atTop 0] with n hn hp
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hp
    rw [show -(1/2 + ε) = 1/2 - ε - 1 by ring,Real.rpow_sub_one hn0.ne',
      norm_div,norm_div,Real.norm_of_nonneg hn0.le,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn hn0.le
  exact z.trans_tendsto ((tendsto_rpow_neg_atTop (by linarith : 0 < (1:ℝ)/2 + ε)).comp
    tendsto_natCast_atTop_atTop)

theorem solution : Audit.A2887.claim_3 ↔ Audit.A2887s3.claim_1 := by
  constructor
  · intro h x ε he hx
    have hx' : (fun n => (x n : ℂ)) =O[atTop]
        (fun n : ℕ => (n:ℝ) ^ (1/2 - ε)) := by
      rw [← isBigO_norm_left]
      simp only [Complex.norm_real]
      exact hx.norm_left
    obtain ⟨r,hr,ord⟩ := h ε he _ hx'
    have e (n : ℕ) : (realErr n (x n) : ℂ) = r n := by
      simp only [realErr,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,
        Complex.ofReal_add,Complex.ofReal_exp,Complex.ofReal_one,Complex.ofReal_natCast,hr]
      field_simp
      ring
    rw [← isBigO_norm_left]
    refine ord.norm_left.congr ?_ (fun _ => rfl)
    intro n
    rw [← e,Complex.norm_real]
    rfl
  · intro h ε he x hx
    have ord : (fun n => realErr n (-4 * ‖x n‖)) =O[atTop]
        fun n : ℕ => (n:ℝ) ^ (-ε) := h _ ε he (hx.norm_left.const_mul_left (-4))
    have conv := ord.trans_tendsto ((tendsto_rpow_neg_atTop he).comp
      tendsto_natCast_atTop_atTop)
    refine ⟨fun n => cErr n (x n),?_,?_⟩
    · intro n
      unfold cErr
      rw [add_sub_cancel, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
    · refine IsBigO.trans (IsBigO.of_bound 2 ?_) ord
      filter_upwards [eventually_gt_atTop 0,(goesSmall he x hx).eventually_lt_const
        (by norm_num : (0:ℝ) < 1/4),conv.eventually_const_lt (by norm_num : -(1/2:ℝ) < 0)]
        with n hn hs he'
      exact compareErr n hn (x n) hs he'

end Sub.S2887s3
