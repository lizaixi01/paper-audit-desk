import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Audit.A11319
import Audit.A11319s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11386

open MeasureTheory

noncomputable def scDen (w : ℂ) (t : ℝ) : ℂ := 1 + 2*w*(Real.cos t : ℂ) + w^2

noncomputable def scWave (k : ℕ) (t : ℝ) : ℂ := (Real.sin ((k : ℝ)*t) : ℂ)

noncomputable def scTerm (w : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (Real.sin t : ℂ) * (scWave (n+1) t + w * scWave n t) / scDen w t

noncomputable def scJ (w : ℂ) (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..Real.pi, scTerm w n t

noncomputable def scIntegral (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi) : ℝ) : ℂ) / ((x : ℂ) - z)

theorem scDenLower {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    (1 - ‖w‖)^2 ≤ ‖scDen w t‖ := by
  let u := Complex.exp ((t : ℂ) * Complex.I)
  let v := Complex.exp (-(t : ℂ) * Complex.I)
  have huv : u * v = 1 := by
    unfold u v
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hfactor : scDen w t = (1 + w*u) * (1 + w*v) := by
    rw [scDen, Complex.ofReal_cos, Complex.cos]
    change 1 + 2*w*((u + v) / 2) + w^2 = _
    calc
      _ = 1 + w*(u + v) + w^2*(u*v) := by rw [huv]; ring
      _ = _ := by ring
  have hl (z : ℂ) (hz : ‖z‖ = 1) : 1 - ‖w‖ ≤ ‖1 + w*z‖ := by
    simpa only [norm_one, norm_neg, norm_mul, hz, mul_one, sub_neg_eq_add] using
      norm_sub_norm_le (1 : ℂ) (-(w*z))
  rw [hfactor, norm_mul, sq]
  exact mul_le_mul (hl u (Complex.norm_exp_ofReal_mul_I t))
    (hl v (by unfold v; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]))
    (sub_nonneg.mpr hw.le) (norm_nonneg _)

theorem scDenNonzero {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) : scDen w t ≠ 0 := by
  exact norm_pos_iff.mp ((pow_pos (sub_pos.mpr hw) 2).trans_le (scDenLower hw t))

theorem scTermBound {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖scJ w n‖ ≤ C := by
  refine ⟨((1 + ‖w‖) / (1 - ‖w‖)^2) * |Real.pi - 0|, ?_⟩
  intro n
  unfold scJ
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  have hs (x : ℝ) : ‖(Real.sin x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one x
  have ha (k : ℕ) : ‖scWave k t‖ ≤ 1 := hs ((k : ℝ) * t)
  rw [scTerm, norm_div, norm_mul]
  refine div_le_div₀ (add_nonneg zero_le_one (norm_nonneg w)) ?_
    (pow_pos (sub_pos.mpr hw) 2) (scDenLower hw t)
  calc
    _ ≤ 1 * (1 + ‖w‖ * 1) := by
      refine mul_le_mul (hs t) ((norm_add_le _ _).trans ?_) (norm_nonneg _) zero_le_one
      rw [norm_mul]
      exact add_le_add (ha (n+1)) (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg w))
    _ = _ := by rw [one_mul, mul_one]

theorem scStepWave (n : ℕ) (t : ℝ) :
    scWave (n+1+1) t = 2 * (Real.cos t : ℂ) * scWave (n+1) t - scWave n t := by
  unfold scWave
  norm_cast
  rw [show (↑(n+1+1 : ℕ) : ℝ) * t = ↑(n+1 : ℕ) * t + t by push_cast; ring,
      show (n : ℝ) * t = ↑(n+1 : ℕ) * t - t by push_cast; ring,
      Real.sin_add, Real.sin_sub]
  ring

theorem scStepPoint {w : ℂ} (hn : ∀ t : ℝ, scDen w t ≠ 0) (n : ℕ) (t : ℝ) :
    scTerm w n t + w * scTerm w (n+1) t =
      ((Real.sin t * Real.sin (↑(n+1 : ℕ) * t) : ℝ) : ℂ) := by
  unfold scTerm
  rw [scStepWave, ← mul_div_assoc, ← add_div, div_eq_iff (hn t), Complex.ofReal_mul]
  unfold scWave scDen
  ring

theorem scStepCos (k : ℕ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (Nat.cast_ne_zero.mpr hk),
    integral_cos, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, sub_zero, smul_zero]

theorem scStepOrth (n : ℕ) :
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t * Real.sin (↑(n+1 : ℕ) * t)) =
      if n = 0 then Real.pi / 2 else 0 := by
  by_cases hz : n = 0
  · subst n
    simp [← sq, integral_sin_sq]
  rw [ite_eq_right hz]
  have hi (k : ℕ) : IntervalIntegrable (fun t => Real.cos ((k : ℝ) * t)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  calc
    _ = ∫ t in (0 : ℝ)..Real.pi,
        (Real.cos ((n : ℝ) * t) - Real.cos (↑(n+1+1 : ℕ) * t)) / 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [show (↑(n+1+1 : ℕ) : ℝ) * t = ↑(n+1 : ℕ) * t + t by push_cast; ring,
          show (n : ℝ) * t = ↑(n+1 : ℕ) * t - t by push_cast; ring,
          Real.cos_add, Real.cos_sub]
      ring
    _ = 0 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hi n) (hi (n+1+1)),
        scStepCos n hz, scStepCos (n+1+1) (Nat.succ_ne_zero _), sub_zero, zero_div]

theorem scStep {w : ℂ} (hn : ∀ t : ℝ, scDen w t ≠ 0) (n : ℕ) :
    scJ w n + w * scJ w (n+1) = if n = 0 then (Real.pi : ℂ) / 2 else 0 := by
  have hi (k : ℕ) : IntervalIntegrable (scTerm w k) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    unfold scTerm
    apply Continuous.div _ _ hn
    · unfold scWave
      fun_prop
    · unfold scDen
      fun_prop
  unfold scJ
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi n) ((hi (n+1)).const_mul w)]
  simp_rw [scStepPoint hn n]
  rw [intervalIntegral.integral_ofReal, scStepOrth]
  split <;> simp

theorem scChange {w : ℂ} (hw : w ≠ 0) (hn : ∀ t : ℝ, scDen w t ≠ 0) :
    scIntegral (-(w+w⁻¹)) = 2 * w / (Real.pi : ℂ) * scJ w 0 := by
  let g (x : ℝ) : ℂ :=
    ((Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi) : ℝ) : ℂ) / ((x : ℂ) - -(w+w⁻¹))
  have hs : Function.support g ⊆ Set.Ioc (-2 : ℝ) 2 := by
    intro x hx
    have hp : 0 < 4 - x^2 := by
      by_contra! h
      exact hx (by simp [g, max_eq_left h])
    obtain ⟨hl, hr⟩ := abs_lt_of_sq_lt_sq' (a := x) (b := 2) (by linarith) zero_le_two
    exact ⟨hl, hr.le⟩
  let f (t : ℝ) := 2 * Real.cos t
  have hd (t : ℝ) : (f t : ℂ) - -(w+w⁻¹) = scDen w t / w := by
    apply (eq_div_iff hw).2
    rw [sub_neg_eq_add, add_mul, add_mul, inv_mul_cancel₀ hw]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_ofNat, scDen]
    ring
  have hg : ContinuousOn g (f '' Set.uIcc 0 Real.pi) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.max (continuous_const.sub (continuous_id.pow 2))).sqrt.div_const
          (2 * Real.pi))).continuousOn
    · exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
    · rintro _ ⟨t, _, rfl⟩
      rw [hd]
      exact div_ne_zero (hn t) hw
  have hsub := intervalIntegral.integral_deriv_smul_comp'
    (f := f) (f' := fun t => 2 * -Real.sin t) (a := 0) (b := Real.pi) (g := g)
    (fun t _ => (Real.hasDerivAt_cos t).const_mul 2)
    (continuous_const.mul Real.continuous_sin.neg).continuousOn hg
  rw [show f 0 = 2 by simp [f], show f Real.pi = -2 by simp [f]] at hsub
  change (∫ x : ℝ, g x) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    intervalIntegral.integral_symm 2 (-2), ← hsub, ← intervalIntegral.integral_neg,
    scJ, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le Real.pi_pos.le] at ht
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have hrad : Real.sqrt (max 0 (4 - (f t)^2)) = 2 * Real.sin t := by
    have hsq : 4 - (f t)^2 = (2 * Real.sin t)^2 := by
      dsimp [f]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [hsq, max_eq_right (sq_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two hsin)]
  simp only [Function.comp_apply, Complex.real_smul, g]
  rw [hrad, mul_div_mul_left _ _ two_ne_zero, hd, div_div_eq_mul_div]
  simp [scTerm, scWave]
  ring

theorem scClosed {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < 1) :
    scIntegral (-(w+w⁻¹)) = w := by
  have hn := scDenNonzero h
  have he (n : ℕ) : scJ w 1 = (-w)^n * scJ w (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hu := scStep hn (n+1)
      rw [ite_eq_right (Nat.succ_ne_zero _)] at hu
      have hx : scJ w (n+1) = -w * scJ w (n+1+1) := by
        rw [neg_mul]
        exact eq_neg_of_add_eq_zero_left hu
      rw [ih, hx, pow_succ, mul_assoc]
  obtain ⟨C,hC⟩ := scTermBound h
  have hzero : scJ w 1 = 0 := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) h).mul_const C
    rw [zero_mul] at ht
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto' ht
    intro n
    rw [he n, norm_mul, norm_pow, norm_neg]
    exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)
  have hz := scStep hn 0
  rw [ite_eq_left rfl, hzero, mul_zero, add_zero] at hz
  rw [scChange hw hn, hz]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

open Audit.A11319 Audit.A11319s50

theorem scSector168 (p : Params) (N l : ℕ) :
    domainT p N l = domainTilde168 (epsL p N l) := by
  ext w
  constructor
  · rintro ⟨hw,hn⟩
    refine ⟨hw, ?_⟩
    rintro ⟨θ,t,hθ,ht,h1,h⟩
    apply hn
    exact ⟨θ,t,by rw [h, polarC, mul_comm Complex.I],hθ,ht,h1⟩
  · rintro ⟨hw,hn⟩
    refine ⟨hw, ?_⟩
    rintro ⟨θ,t,h,hθ,ht,h1⟩
    apply hn
    exact ⟨θ,t,hθ,ht,h1,by rw [h, polarC, mul_comm Complex.I]⟩

theorem scStar168 (p : Params) (N : ℕ) (z : ℂ) :
    dStar p N z ↔ z ∈ spectral168 p.d
        (logN N ^ (48 * p.a + 1) / (N : ℝ)) (logN N ^ (-p.a / 2 + 1)) := by
  rw [show -p.a / 2 + 1 = 1 - p.a / 2 by ring]
  constructor
  · rintro ⟨⟨hi,ht,he⟩,h⟩
    exact ⟨hi,h,ht,he⟩
  · rintro ⟨hi,h,ht,he⟩
    exact ⟨⟨hi,ht,he⟩,h⟩

theorem scK168 (p : Params) :
    (∀ K : ℝ, K = 2 ∨ K = 2^10 → p.d11 K) ↔
    (∀ K : ℕ, (K = 2 ∨ K = 2 ^ 10) →
      max (((p.w : ℝ) + 1) ^ 2 * 2 ^ (2 * p.w + 10))
        ((2 : ℝ) ^ 8 * ((p.w : ℝ) + 1) * (K : ℝ)) ≤ scale p.d) := by
  constructor
  · intro H K hK
    apply max_le_iff.mpr
    apply H (K : ℝ)
    rcases hK with rfl|rfl
    · left; norm_num
    · right; norm_num
  · intro H K hK
    rcases hK with rfl|rfl
    · have a := max_le_iff.mp (H 2 (Or.inl rfl))
      push_cast at a
      exact a
    · have a := max_le_iff.mp (H (2^10) (Or.inr rfl))
      rw [Nat.cast_pow, Nat.cast_ofNat] at a
      exact a

theorem scRate168 (d : ℕ) {w z : ℂ} (hw : w ∈ upperDisk168)
    (hz : -(w + w⁻¹) = z) : rate d z = ‖w‖ / Real.sqrt ((d : ℝ) - 1) := by
  have hne : w ≠ 0 := fun h => by
    have hi := hw.1
    rw [h,Complex.zero_im] at hi
    exact (lt_irrefl _ hi)
  have he : sc z = w := hz ▸ scClosed hne hw.2
  unfold rate scale
  rw [he]

theorem solution : Audit.A11319.claim_50 ↔ Audit.A11319s50.claim_1 := by
  constructor
  · intro H a ω d δ κ ha hw hδ hδu hκ hκu hd σ hs
    let p : Params := ⟨a,ω,d,δ,κ⟩
    have hp : p.ok := ⟨⟨ha,hδ,hδu,hκ,hκu⟩,ha,hw,hd⟩
    obtain ⟨n,h⟩ := H p hp (σ/2) (half_pos hs)
    refine ⟨max 3 (max (d+1) n), le_max_left _ _, ?_⟩
    intro N hN he
    obtain ⟨h3,hrest⟩ := max_le_iff.mp hN
    obtain ⟨hdN,hn⟩ := max_le_iff.mp hrest
    dsimp only
    intro l hl hu
    obtain ⟨f,g,u⟩ := h N hn (le_trans (by decide : 2 ≤ 3) h3) hdN he l ⟨hl,hu⟩
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨hk,hr,hp',hm⟩ := f z hz
      refine ⟨(scK168 p).mp hk, ?_⟩
      intro w hw' e
      have hq := scRate168 p.d hw' e
      change (logFloor N : ℝ)^2 * rate p.d z ^ l ≤ σ/2 at hr
      rw [hq] at hr hp' hm
      exact ⟨lt_of_le_of_lt hr (half_lt_self hs),hp',
        lt_of_le_of_lt hm (mul_lt_mul_of_pos_right (half_lt_self hs) hp')⟩
    · exact fun z hz => g z ((scStar168 p N z).mpr hz)
    · intro z hz
      have hh := u z hz
      rw [scSector168] at hh
      exact hh
  · intro H p hp ε he
    obtain ⟨⟨ha,hδ,hδu,hκ,hκu⟩,_,hw,hd⟩ := hp
    obtain ⟨n,_,h⟩ := H p.a p.w p.d p.δ p.κ ha hw hδ hδu hκ hκu hd ε he
    refine ⟨n,?_⟩
    intro N hn _ _ hN l hl
    obtain ⟨f,g,u⟩ := h N hn hN l hl.1 hl.2
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨hk,hw'⟩ := f z hz
      obtain ⟨w,hw'',e⟩ := u hz
      have hq := scRate168 p.d hw''.1 e
      obtain ⟨hr,hp',hm⟩ := hw' w hw''.1 e
      refine ⟨(scK168 p).mpr hk, ?_⟩
      unfold ratio
      rw [ite_eq_left rfl, hq]
      exact ⟨hr.le,hp',hm.le⟩
    · exact fun z hz => g ((scStar168 p N z).mp hz)
    · intro z hz
      rw [scSector168]
      exact u hz

end Sub.S11386
