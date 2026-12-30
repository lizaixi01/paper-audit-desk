import Mathlib
import Audit.A9083

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11075

open Audit.A9083 Finset Filter Topology
open scoped Classical

-- [REPAIR] L125,128,585,678,802 use convex differentiable losses and a nonempty convex feasible set. ksFull5 and ksFull7 prove the full bounds WITHOUT closedness. The frozen versions follow by specialization.
-- [REPAIR] L125,233,665 require positive diagonal weights for inverse and projection. We quantify over runs where these unregularized updates are defined and do not assert a run for arbitrary zero gradients.
-- [REPAIR] L128 and L222-255,655-668 use a positive horizon and dimension, positive step scale and exponential averages with decay in [0,1). In L241 the ratio also needs positive beta2.
-- [REPAIR] L128 uses i and t for one summation index. We sum the actual losses and compare to the best single fixed decision. No restriction to a particular minimizer is required.
-- Instead of applying a bound for arbitrary momentum schedules, we use the decreasing coefficient p/(1-p) of the geometric schedule. Its differences telescope after accounting for the iterate displacement.

noncomputable def ksW {d : ℕ} (α : ℝ) (v : ℕ → Fin d → ℝ) (t : ℕ) (i : Fin d) : ℝ :=
  Real.sqrt (v t i) / (α / Real.sqrt (t:ℝ))

noncomputable def ksCost {d : ℕ} (w m : Fin d → ℝ) : ℝ :=
  ∑ i, (m i)^2 / w i

noncomputable def ksDot {d : ℕ} (m x y : Fin d → ℝ) : ℝ :=
  ∑ i, m i * (x i - y i)

noncomputable def ksPot {d : ℕ} (w x y : Fin d → ℝ) : ℝ :=
  (∑ i, w i * (x i - y i)^2) / 2

noncomputable def ksCap {d : ℕ} (D : ℝ) (w : Fin d → ℝ) : ℝ :=
  D^2 / 2 * ∑ i, w i

def ksProblem {d : ℕ} (T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf : ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  0 < d ∧ 1 ≤ T ∧ F.Nonempty ∧ Convex ℝ F ∧
  HasBoundedInfDiam F D_inf ∧ 0 ≤ G_inf ∧
  (∀ t : ℕ, 1 ≤ t → t ≤ T → ConvexOn ℝ F (f t)) ∧
  (∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ x ∈ F, HasGradAt (f t) (grad_f t x) x) ∧
  (∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ x ∈ F, ∀ i : Fin d, |grad_f t x i| ≤ G_inf)


theorem ksForget {d T : ℕ} {F : Set (Fin d → ℝ)} {D G : ℝ}
    {f : ℕ → (Fin d → ℝ) → ℝ} {df : ℕ → (Fin d → ℝ) → Fin d → ℝ}
    (h : IsFiniteOnlineConvexProblem T F D G f df) : ksProblem T F D G f df := by
  obtain ⟨hd,ht,hn,_,hh⟩ := h
  exact ⟨hd,ht,hn,hh⟩

theorem ksProject {d : ℕ} {F : Set (Fin d → ℝ)} {w x u m : Fin d → ℝ} {a : ℝ}
    (hF : Convex ℝ F) (hx : x ∈ F) (hw : ∀ i, 0 < w i) (ha : 0 < a)
    (hu : IsWeightedProj F w (fun i => x i - a * m i / w i) u) :
    let W := fun i => w i / a
    ksDot m x u ≤ ksCost W m ∧
    ∀ y ∈ F, ksDot m x y ≤ ksPot W x y - ksPot W u y + ksCost W m := by
  intro W
  have hW (i : Fin d) : 0 < W i := div_pos (hw i) ha
  have hfirst (y : Fin d → ℝ) (hy : y ∈ F) :
      ksDot m u y ≤ ksPot W x y - ksPot W u y - ksPot W x u := by
    let q (i : Fin d) := (W i * (u i - x i) + m i) * (y i - u i)
    let r (i : Fin d) := W i * (y i - u i)^2 / 2
    have h0 : 0 ≤ ∑ i, q i := by
      have hlim : Tendsto (fun t : ℝ => (∑ i, q i) + t * ∑ i, r i)
          (𝓝[>] 0) (𝓝 (∑ i, q i)) := by
        have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds (x := ∑ i, q i)).add (ht.mul_const (∑ i, r i)))
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds] with t ht ht'
      change 0 < t at ht
      have hh := hu.2 _ (hF.add_smul_sub_mem hu.1 hy ⟨ht.le, ht'.le⟩)
      have hp := sub_nonneg.mpr hh
      apply nonneg_of_mul_nonneg_right _ (show 0 < 2*a*t by positivity)
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      rw [← sum_sub_distrib] at hp
      refine hp.trans_eq (sum_congr rfl ?_)
      intro i _
      have hi := hw i
      simp only [q, r, W, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    have he : (∑ i, q i) = ksPot W x y - ksPot W u y - ksPot W x u - ksDot m u y := by
      simp only [ksPot, ksDot, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by dsimp [q]; ring)
    exact sub_nonneg.mp (h0.trans_eq he)
  have ha' : 2 * ksPot W x u ≤ ksDot m x u := by
    have hrev : ksDot m u x = -ksDot m x u := by
      rw [ksDot, ksDot, ← sum_neg_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    have hs : ksPot W u x = ksPot W x u := by
      simp only [ksPot]
      congr 1
      exact sum_congr rfl (fun i _ => by ring)
    have hxx : ksPot W x x = 0 := by simp [ksPot]
    linarith [hfirst x hx]
  have hyng : 2 * ksDot m x u ≤ ksCost W m + 2 * ksPot W x u := by
    rw [ksDot, ksCost, ksPot, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← sub_le_iff_le_add, le_div_iff₀ (hW i)]
    nlinarith only [sq_nonneg (m i - W i * (x i - u i))]
  have hmu : ksDot m x u ≤ ksCost W m := by linarith
  refine ⟨hmu, ?_⟩
  intro y hy
  have hsum : ksDot m x y = ksDot m x u + ksDot m u y := by
    simp only [ksDot, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hn : 0 ≤ ksPot W x u := div_nonneg
    (sum_nonneg (fun i _ => mul_nonneg (hW i).le (sq_nonneg _))) (by norm_num)
  linarith [hfirst y hy]

theorem ksGrad {d : ℕ} {F : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    {x y g : Fin d → ℝ} (hf : ConvexOn ℝ F f) (hx : x ∈ F) (hy : y ∈ F)
    (hg : HasGradAt f g x) : f x - f y ≤ ksDot g x y := by
  let z : ℝ → Fin d → ℝ := fun t => x + t • (y-x)
  have hz : HasDerivAt z (y-x) 0 := by
    simpa only [one_smul, z] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).const_add x)
  have hg' : HasFDerivAt f (gradCLM g) (z 0) := by simpa [z, HasGradAt] using hg
  have hd := hg'.comp_hasDerivAt (0:ℝ) hz
  have he : gradCLM g (y-x) ≤ f y - f x := by
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with t ht ht'
    change 0 < t at ht
    have hseg : z t = (1-t) • x + t • y := by
      simp only [z, sub_smul, one_smul, smul_sub]
      abel
    have hl := hf.2 hx hy (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hl
    have h0 : z 0 = x := by simp [z]
    simp only [Function.comp_apply, zero_add, h0, smul_eq_mul, hseg]
    rw [inv_mul_le_iff₀ ht]
    linarith
  have hs : gradCLM g (y-x) = -ksDot g x y := by
    simp only [gradCLM, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul, ksDot, ← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  linarith

theorem ksATri {p m g : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |p*m+(1-p)*g| ≤ p*|m|+(1-p)*|g| := by
  simpa only [abs_mul, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp')] using
    abs_add_le (p*m) ((1-p)*g)

theorem ksACap {T : ℕ} {b : ℝ} {p g m v w : ℕ → ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hm : m 0 = 0) (hv : v 0 = 0) (hw : w 0 = 0)
    (hp : ∀ t < T, 0 ≤ p (t+1) ∧ p (t+1) ≤ 1)
    (hm' : ∀ t < T, m (t+1) = p (t+1)*m t + (1-p (t+1))*g (t+1))
    (hv' : ∀ t < T, v (t+1) = b * v t + (1-b)*(g (t+1))^2)
    (hw' : ∀ t < T, w (t+1) = max (w t) (v (t+1)))
    (t : ℕ) (ht : t ≤ T) : 0 ≤ v t ∧ Real.sqrt (1-b)*|m t| ≤ Real.sqrt (w t) := by
  induction t with
  | zero => simp [hm, hv, hw]
  | succ t ih =>
    obtain ⟨hv0, hcap⟩ := ih (by omega)
    have hlt : t < T := ht
    have hvle : (1-b)*(g (t+1))^2 ≤ v (t+1) := by
      rw [hv' t hlt]
      exact le_add_of_nonneg_left (mul_nonneg hb0.le hv0)
    have hbm := sub_nonneg.mpr hb1.le
    refine ⟨(mul_nonneg hbm (sq_nonneg _)).trans hvle, ?_⟩
    have hmle : Real.sqrt (1-b)*|m t| ≤ Real.sqrt (w (t+1)) :=
      hcap.trans (Real.sqrt_le_sqrt (by rw [hw' t hlt]; exact le_max_left _ _))
    have hgle : Real.sqrt (1-b)*|g (t+1)| ≤ Real.sqrt (w (t+1)) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hbm]
      exact Real.sqrt_le_sqrt (hvle.trans (by rw [hw' t hlt]; exact le_max_right _ _))
    obtain ⟨hp0,hp1⟩ := hp t hlt
    rw [hm' t hlt]
    refine (mul_le_mul_of_nonneg_left (ksATri hp0 hp1) (Real.sqrt_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hmle hp0,
      mul_le_mul_of_nonneg_left hgle (sub_nonneg.mpr hp1)]

theorem ksATerm {α b t w m : ℝ} (ha : 0 < α) (hb : b < 1) (ht : 0 < t) (hw : 0 < w)
    (h : Real.sqrt (1-b)*|m| ≤ Real.sqrt w) :
    m^2 / (Real.sqrt w / (α / Real.sqrt t)) ≤
      α / Real.sqrt (1-b) * (|m| / Real.sqrt t) := by
  have hc : 0 < Real.sqrt (1-b) := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  have htt := Real.sqrt_pos.mpr ht
  have hww := Real.sqrt_pos.mpr hw
  field_simp
  rw [← sq_abs m, pow_two, mul_comm (|m| * |m|), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg m)

theorem ksAStep {t : ℕ} {p β m g : ℝ} (hp : 0 ≤ p) (hp' : p ≤ β) (hb : β < 1)
    (hm : t = 0 → m = 0) :
    |p*m + (1-p)*g| / Real.sqrt ((t+1 : ℕ):ℝ) ≤
      β * (|m| / Real.sqrt (t:ℝ)) + |g| / Real.sqrt ((t+1 : ℕ):ℝ) := by
  have htri : |p*m + (1-p)*g| ≤ β * |m| + |g| := by
    refine (ksATri hp (hp'.trans hb.le)).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hp' (abs_nonneg _)
    · exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  refine (div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc]
  refine add_le_add_left ?_ _
  apply mul_le_mul_of_nonneg_left _ (hp.trans hp')
  by_cases hz : t = 0
  · simp [hm hz]
  · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (Real.sqrt_le_sqrt (by norm_num))

theorem ksASum {T : ℕ} {β : ℝ} {p g m : ℕ → ℝ} (hb : β < 1) (hm : m 0 = 0)
    (hp : ∀ t < T, 0 ≤ p (t+1) ∧ p (t+1) ≤ β)
    (hm' : ∀ t < T, m (t+1) = p (t+1)*m t + (1-p (t+1))*g (t+1))
    (s : ℕ) (hs : s ≤ T) :
    (1-β)*(∑ t ∈ Icc 1 s, |m t| / Real.sqrt (t:ℝ)) + β*(|m s| / Real.sqrt (s:ℝ)) ≤
      ∑ t ∈ Icc 1 s, |g t| / Real.sqrt (t:ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hlt : s < T := hs
    have hstep := ksAStep (t := s) (g := g (s+1)) (hp s hlt).1 (hp s hlt).2 hb
      (show s = 0 → m s = 0 from fun he => he.symm ▸ hm)
    rw [← hm' s hlt] at hstep
    rw [sum_Icc_succ_top (by omega : 1 ≤ s+1), sum_Icc_succ_top (by omega : 1 ≤ s+1)]
    linarith only [ih (by omega), hstep]

theorem ksAHarm {T : ℕ} (g : ℕ → ℝ) :
    (∑ t ∈ Icc 1 T, |g t| / Real.sqrt (t:ℝ)) ≤
      Real.sqrt (1 + Real.log (T:ℝ)) * Real.sqrt (∑ t ∈ Icc 1 T, (g t)^2) := by
  have hhs : ∑ t ∈ Icc 1 T, ((Real.sqrt (t:ℝ))⁻¹)^2 ≤ 1 + Real.log (T:ℝ) := by
    simpa only [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), harmonic_eq_sum_Icc,
      Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log T
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Icc 1 T)
    (fun t => |g t|) (fun t => (Real.sqrt (t:ℝ))⁻¹)
  simp only [sq_abs, ← div_eq_mul_inv] at h
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhs) (Real.sqrt_nonneg _))

theorem ksAMS {d T : ℕ} {α β b : ℝ} {p : ℕ → ℝ} {g m v w : ℕ → Fin d → ℝ}
    (ht : 1 ≤ T) (ha : 0 < α) (hβ : 0 ≤ β) (hb : β < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hm : m 0 = 0) (hv : v 0 = 0) (hw : w 0 = 0)
    (hp : ∀ t < T, 0 ≤ p (t+1) ∧ p (t+1) ≤ β)
    (hm' : ∀ t < T, ∀ i, m (t+1) i = p (t+1)*m t i + (1-p (t+1))*g (t+1) i)
    (hv' : ∀ t < T, ∀ i, v (t+1) i = b * v t i + (1-b)*(g (t+1) i)^2)
    (hw' : ∀ t < T, ∀ i, w (t+1) i = max (w t i) (v (t+1) i))
    (hpos : ∀ t < T, ∀ i, 0 < w (t+1) i) :
    (∑ t ∈ Icc 1 T, ksCost (ksW α w t) (m t)) ≤
    α * Real.sqrt (1 + Real.log (T:ℝ)) / ((1-β)*Real.sqrt (1-b)) * ∑ i, gradCoordNorm g T i := by
  unfold ksCost
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcap := ksACap (p := p) (g := fun t => g t i) (m := fun t => m t i)
    (v := fun t => v t i) (w := fun t => w t i) hb0 hb1
    (congrFun hm i) (congrFun hv i) (congrFun hw i)
    (fun t h => ⟨(hp t h).1, (hp t h).2.trans hb.le⟩)
    (fun t h => hm' t h i) (fun t h => hv' t h i) (fun t h => hw' t h i)
  have hs := ksASum (g := fun t => g t i) (m := fun t => m t i)
    hb (congrFun hm i) hp (fun t h => hm' t h i) T le_rfl
  have hlast : 0 ≤ β * (|m T i| / Real.sqrt (T:ℝ)) :=
    mul_nonneg hβ (div_nonneg (abs_nonneg _) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).le)
  have hsum : (∑ t ∈ Icc 1 T, |m t i| / Real.sqrt (t:ℝ)) ≤
      Real.sqrt (1 + Real.log (T:ℝ)) * gradCoordNorm g T i / (1-β) := by
    apply (le_div_iff₀' (sub_pos.mpr hb)).mpr
    exact ((le_add_of_nonneg_right hlast).trans hs).trans (ksAHarm (fun t => g t i))
  calc
    _ ≤ α / Real.sqrt (1-b) * ∑ t ∈ Icc 1 T, |m t i| / Real.sqrt (t:ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun t h => ?_)
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
      have hwpos : 0 < w t i := by
        obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
        exact hpos t hu i
      exact ksATerm ha hb1 (Nat.cast_pos.mpr hl) hwpos (hcap t hu).2
    _ ≤ α / Real.sqrt (1-b) *
        (Real.sqrt (1 + Real.log (T:ℝ)) * gradCoordNorm g T i / (1-β)) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg ha.le (Real.sqrt_nonneg _))
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem ksNCProd {d T : ℕ} {q : ℕ → ℝ} {g v : ℕ → Fin d → ℝ}
    (hv : v 0 = 0)
    (hv' : ∀ t < T, ∀ i, v (t+1) i = q (t+1) * v t i + (1-q (t+1))*(g (t+1) i)^2)
    {t : ℕ} (ht : t ≤ T) (i : Fin d) :
    ∑ j ∈ Icc 1 t, (∏ l ∈ Icc (j + 1) t, q l) * (1 - q j) * (g j i) ^ 2 = v t i := by
  induction t with
  | zero => simp [hv]
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ t+1), hv' t ht, ← ih (by omega), Finset.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro j hj
      rw [prod_Icc_succ_top (by have := (mem_Icc.mp hj).2; omega : j+1 ≤ t+1)]
      ring
    · simp

theorem ksNCGrad {d T : ℕ} {q : ℕ → ℝ} {g v : ℕ → Fin d → ℝ}
    (hq : ∀ t < T, q (t+1) = 1 - 1 / ((t+1 : ℕ):ℝ))
    (hv' : ∀ t < T, ∀ i, v (t+1) i = q (t+1) * v t i + (1-q (t+1))*(g (t+1) i)^2)
    {t : ℕ} (ht : t ≤ T) (i : Fin d) :
    gradCoordNorm g t i = Real.sqrt (v t i) * Real.sqrt (t : ℝ) := by
  have hsum : ∑ j ∈ Icc 1 t, (g j i)^2 = (t : ℝ) * v t i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ t+1), ih (by omega), hv' t ht, hq t ht,
        Nat.cast_add, Nat.cast_one]
      field_simp
      ring
  rw [gradCoordNorm, hsum, Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]

theorem ksNCStep {p β a z r R : ℝ} (hp : 0 ≤ p) (hpb : p ≤ β) (hb : β < 1)
    (hr : 0 < r ∨ a = 0) (hR : 0 < R) (hrr : r ≤ R) (hsq : R^2 = r^2 + z^2) :
    (p*a + (1-p)*z)^2 / R ≤ β * (a^2/r) + 2*(R-r) := by
  have hs : (p*a + (1-p)*z)^2 ≤ β*a^2 + z^2 := by
    have h₁ := mul_nonneg (mul_nonneg hp (by linarith : 0 ≤ 1-p)) (sq_nonneg (a-z))
    have h₂ := mul_nonneg (sub_nonneg.mpr hpb) (sq_nonneg a)
    have h₃ := mul_nonneg hp (sq_nonneg z)
    linarith only [h₁, h₂, h₃]
  have hr' : a^2/R ≤ a^2/r := by
    rcases hr with hr | rfl
    · exact div_le_div_of_nonneg_left (sq_nonneg _) hr hrr
    · simp
  calc
    _ ≤ (β*a^2 + z^2) / R := div_le_div_of_nonneg_right hs hR.le
    _ = β * (a^2/R) + z^2/R := by rw [add_div, mul_div_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hr' (hp.trans hpb))
      ((div_le_iff₀ hR).mpr (by nlinarith [sq_nonneg (R-r)]))

theorem ksNCTel {T : ℕ} {β : ℝ} {U G : ℕ → ℝ}
    (h₀ : U 0 = 0) (hg : G 0 = 0)
    (hstep : ∀ t < T, U (t+1) ≤ β * U t + 2*(G (t+1) - G t)) :
    (1-β) * (∑ t ∈ Icc 1 T, U t) + β * U T ≤ 2 * G T := by
  induction T with
  | zero => simp [h₀, hg]
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ t+1)]
    linarith only [ih (fun j hj => hstep j (by omega)), hstep t t.lt_succ_self]

theorem ksNC {d T : ℕ} {α β ζ : ℝ} {p q : ℕ → ℝ} {g m v : ℕ → Fin d → ℝ}
    (hd : 0 < d) (ht : 1 ≤ T) (ha : 0 < α) (hβ : 0 ≤ β) (hb : β < 1) (hz : 0 < ζ)
    (hm : m 0 = 0) (hv : v 0 = 0)
    (hp : ∀ t < T, 0 ≤ p (t+1) ∧ p (t+1) ≤ β)
    (hq : ∀ t < T, q (t+1) = 1 - 1 / ((t+1 : ℕ):ℝ))
    (hm' : ∀ t < T, ∀ i, m (t+1) i = p (t+1)*m t i + (1-p (t+1))*g (t+1) i)
    (hv' : ∀ t < T, ∀ i, v (t+1) i = q (t+1) * v t i + (1-q (t+1))*(g (t+1) i)^2)
    (hpos : ∀ t < T, ∀ i, 0 < v (t+1) i)
    (hcond : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
        (1 / (α / Real.sqrt (T : ℝ))) *
          Real.sqrt (∑ j ∈ Icc 1 t, (∏ l ∈ Icc (j + 1) t, q l) * (1 - q j) * (g j i) ^ 2) ≥
        (1 / ζ) * Real.sqrt (∑ j ∈ Icc 1 t, (g j i) ^ 2)) :
    (∀ t ≤ T, ∀ i, ksW α v t i = gradCoordNorm g t i / α) ∧
    (∑ t ∈ Icc 1 T, ksCost (ksW α v t) (m t)) ≤
    2 * ζ / (1-β)^2 * ∑ i, gradCoordNorm g T i := by
  have hw (t : ℕ) (ht' : t ≤ T) (i : Fin d) :
      ksW α v t i = gradCoordNorm g t i / α := by
    rw [ksW, div_div_eq_mul_div, ksNCGrad hq hv' ht']
  have hgpos (t : ℕ) (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) (i : Fin d) :
      0 < gradCoordNorm g t i := by
    rw [ksNCGrad hq hv' ht₂]
    have hh : 0 < v t i := by
      cases t with
      | zero => omega
      | succ t => exact hpos t ht₂ i
    positivity
  have haz : α ≤ ζ := by
    let i : Fin d := ⟨0, hd⟩
    have hh := hcond T ht le_rfl i
    rw [ksNCProd hv hv' le_rfl, one_div, ← div_eq_inv_mul, one_div, ← div_eq_inv_mul] at hh
    change gradCoordNorm g T i / ζ ≤ ksW α v T i at hh
    rw [hw T le_rfl] at hh
    exact le_of_mul_le_mul_left ((div_le_div_iff₀ hz ha).mp hh) (hgpos T ht le_rfl i)
  refine ⟨hw, ?_⟩
  unfold ksCost
  rw [sum_comm, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  let G := fun t => gradCoordNorm g t i
  let U := fun t => (m t i)^2 / G t
  have hg₀ : G 0 = 0 := by simp [G, gradCoordNorm]
  have hu₀ : U 0 = 0 := by simp [U, hm]
  have hg : 0 < G T := hgpos T ht le_rfl i
  have hstep (t : ℕ) (htt : t < T) :
      U (t+1) ≤ β * U t + 2*(G (t+1) - G t) := by
    have hr : 0 < G t ∨ m t i = 0 := by
      by_cases h : t = 0
      · right; simp [h, hm]
      · exact .inl (hgpos t (by omega) htt.le i)
    have hR : 0 < G (t+1) := hgpos _ (by omega) htt i
    have hsq (j : ℕ) : G j ^ 2 = ∑ k ∈ Icc 1 j, (g k i)^2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have hdiff : G (t+1)^2 = G t ^ 2 + (g (t+1) i)^2 := by
      rw [hsq, hsq t, sum_Icc_succ_top (by omega : 1 ≤ t+1)]
    have hle : G t ≤ G (t+1) := by nlinarith [sq_nonneg (g (t+1) i)]
    unfold U
    rw [hm' t htt i]
    exact ksNCStep (hp t htt).1 (hp t htt).2 hb hr hR hle hdiff
  have htel := ksNCTel hu₀ hg₀ hstep
  have hu : (1-β) * (∑ t ∈ Icc 1 T, U t) ≤ 2 * G T :=
    (le_add_of_nonneg_right (mul_nonneg hβ (div_nonneg (sq_nonneg _) hg.le))).trans htel
  have hb₁ := sub_pos.mpr hb
  calc
    _ = α * ∑ t ∈ Icc 1 T, U t := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t ht'
      unfold U G
      rw [hw t (mem_Icc.mp ht').2, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    _ ≤ α * (2 * G T / (1-β)) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      rw [le_div_iff₀ hb₁, mul_comm]
      exact hu
    _ = 2 * α / (1-β) * G T := by ring
    _ ≤ 2 * ζ / (1-β)^2 * G T := by
      apply mul_le_mul_of_nonneg_right _ hg.le
      exact div_le_div₀ (by positivity) (by linarith only [haz]) (by positivity)
        (pow_le_of_le_one hb₁.le (by linarith) (by decide))

theorem ksSlack {d : ℕ} (w z x y : Fin d → ℝ) {D : ℝ}
    (hxy : ∀ i, |x i - y i| ≤ D) (hwz : ∀ i, w i ≤ z i) :
    ksCap D w - ksPot w x y ≤ ksCap D z - ksPot z x y := by
  have h (u : Fin d → ℝ) : ksCap D u - ksPot u x y =
      ∑ i, (D^2 - (x i - y i)^2)/2 * u i := by
    unfold ksCap ksPot
    rw [mul_sum, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [h,h]
  apply sum_le_sum
  intro i _
  have ht := pow_le_pow_left₀ (abs_nonneg _) (hxy i) 2
  rw [sq_abs] at ht
  exact mul_le_mul_of_nonneg_left (hwz i) (by linarith)

theorem ksYoung {d : ℕ} {w x y m : Fin d → ℝ} {D : ℝ} (hw : ∀ i, 0 < w i)
    (hxy : ∀ i, |x i - y i| ≤ D) :
    ksDot m x y ≤ ksCap D w + ksCost w m := by
  unfold ksDot ksCap ksCost
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ht := pow_le_pow_left₀ (abs_nonneg _) (hxy i) 2
  rw [sq_abs] at ht
  have hp := hw i
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hp]
  nlinarith only [sq_nonneg (m i - w i * (x i - y i)), sq_nonneg (m i),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (w i))]

theorem ksLin {d : ℕ} {m m' g : Fin d → ℝ} {p : ℝ} (hp : p < 1)
    (hm : ∀ i, m' i = p * m i + (1-p) * g i) (x y : Fin d → ℝ) :
    ksDot g x y = ksDot m' x y + p/(1-p) * ksDot m' x y - p/(1-p) * ksDot m x y := by
  have hne : 1-p ≠ 0 := by linarith
  unfold ksDot
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [hm i]
  field_simp
  ring

theorem ksRound {d : ℕ} {D p b a : ℝ} {m m' x u y w z g : Fin d → ℝ}
    {A : ℝ} (hp : p < 1) (ha : 0 ≤ a) (hap : a ≤ p/(1-p)) (hb : 1+p/(1-p) ≤ b)
    (hm : ∀ i, m' i = p * m i + (1-p) * g i)
    (hw : ∀ i, 0 < w i) (hxy : ∀ i, |x i - y i| ≤ D)
    (hzw : ∀ i, z i ≤ w i) (hcap : ksCap D w ≤ A)
    (hmove : ksDot m' x u ≤ ksCost w m')
    (hproj : ksDot m' x y ≤ ksPot w x y - ksPot w u y + ksCost w m') :
    ksDot g x y ≤
      (ksCap D w - ksPot w u y + a * (ksDot m' u y - A)) -
      (ksCap D z - ksPot z x y + p/(1-p) * (ksDot m x y - A)) + b * ksCost w m' := by
  have hpos : 0 ≤ ksCost w m' :=
    sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)
  have htri : ksDot m' x y = ksDot m' x u + ksDot m' u y := by
    unfold ksDot
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hy : ksDot m' x y ≤ A + ksCost w m' :=
    (ksYoung hw hxy).trans (add_le_add_left hcap _)
  rw [ksLin hp hm]
  linarith only [ksSlack z w x y hxy hzw, hproj,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hap),
    mul_le_mul_of_nonneg_left (show ksDot m' x y ≤ ksCost w m' + ksDot m' u y by
      linarith only [htri,hmove]) ha, mul_le_mul_of_nonneg_right hb hpos]

theorem ksDecay {T : ℕ} {p : ℕ → ℝ} {β l : ℝ} (hβ : 0 ≤ β) (_hb : β < 1)
    (hl : 0 ≤ l) (hl' : l < 1) (hp : ∀ t < T, p (t+1) = β * l^t) :
    ∀ t < T, 0 ≤ p (t+1) ∧ p (t+1) ≤ β := by
  intro t ht
  rw [hp t ht]
  exact ⟨by positivity, mul_le_of_le_one_right hβ (pow_le_one₀ hl hl'.le)⟩

theorem ksCoefficient {T : ℕ} {p : ℕ → ℝ} {β l : ℝ} (hβ : 0 ≤ β) (hb : β < 1)
    (hl : 0 ≤ l) (hl' : l < 1) (hp : ∀ t < T, p (t+1) = β * l^t) :
    ∃ a : ℕ → ℝ, a 0 = β / (1-β) ∧ (0 < T → a T = 0) ∧
    ∀ t < T, a t = p (t+1) / (1-p (t+1)) ∧ 0 ≤ a (t+1) ∧
      a (t+1) ≤ p (t+1) / (1-p (t+1)) ∧ 1+p (t+1) / (1-p (t+1)) ≤ 1/(1-β) := by
  let a := fun t : ℕ => if t = T ∧ 0 < T then (0:ℝ) else β*l^t / (1-β*l^t)
  refine ⟨a, by simp [a]; omega, fun ht => by simp [a, ht], ?_⟩
  intro t ht
  have ht' := (ksDecay hβ hb hl hl' hp t ht).2
  rw [hp t ht] at ht' ⊢
  have hp' : 0 < 1 - β*l^t := by linarith
  have hn : β*l^(t+1) ≤ β*l^t := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hl'.le
  have hnn : 0 < 1 - β*l^(t+1) := by linarith
  refine ⟨by simp [a, ht.ne], ?_, ?_, ?_⟩
  · unfold a
    split <;> positivity
  · unfold a
    split
    · positivity
    exact div_le_div₀ (by positivity) hn hp' (by linarith)
  · calc
      _ = 1/(1-β*l^t) := by field_simp; ring
      _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)

theorem ksBaseIneq {T : ℕ} (f u P : ℕ → ℝ) (b : ℝ)
    (h : ∀ t < T, f (t+1) ≤ P (t+1) - P t + b * u (t+1)) :
    ∑ i ∈ Icc 1 T, f i ≤ P T - P 0 + b * ∑ i ∈ Icc 1 T, u i := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    linarith only [ih (fun j hj => h j (by omega)), h t (by omega)]

theorem ksCommon {d T : ℕ} {F : Set (Fin d → ℝ)} {D G α β l : ℝ} {p : ℕ → ℝ}
    {f : ℕ → (Fin d → ℝ) → ℝ} {df : ℕ → (Fin d → ℝ) → Fin d → ℝ}
    {x g m v : ℕ → Fin d → ℝ}
    (hf : ksProblem T F D G f df)
    (ha : 0 < α) (hβ : 0 ≤ β) (hb : β < 1) (hl : 0 ≤ l) (hl' : l < 1)
    (hp : ∀ t < T, p (t+1) = β*l^t) (hx : x 1 ∈ F) (hm : m 0 = 0)
    (hg : ∀ t < T, g (t+1) = df (t+1) (x (t+1)))
    (hm' : ∀ t < T, ∀ i, m (t+1) i = p (t+1)*m t i + (1-p (t+1))*g (t+1) i)
    (hpos : ∀ t < T, ∀ i, 0 < v (t+1) i)
    (hmono : ∀ t < T, ∀ i, ksW α v t i ≤ ksW α v (t+1) i)
    (hproj : ∀ t < T, IsWeightedProj F (fun i => Real.sqrt (v (t+1) i))
      (fun i => x (t+1) i - (α / Real.sqrt ((t+1:ℕ):ℝ))*m (t+1) i / Real.sqrt (v (t+1) i))
      (x (t+2))) :
    regret f x F T ≤ 1 / (1-β) * ksCap D (ksW α v T) +
      1 / (1-β) * ∑ t ∈ Icc 1 T, ksCost (ksW α v t) (m t) := by
  obtain ⟨_,ht,hne,hconv,hdiam,_,hcf,hdf,_⟩ := hf
  obtain ⟨a,ha0,haT,hcoef⟩ := ksCoefficient hβ hb hl hl' hp
  let W := ksW α v
  let A := ksCap D (W T)
  let b := 1/(1-β)
  let U := fun t => ksCost (W t) (m t)
  have hcap (t : ℕ) (ht' : t ≤ T) : ksCap D (W t) ≤ A := by
    have hwi (i : Fin d) : ∀ j, t ≤ j → j ≤ T → W t i ≤ W j i := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih =>
        intro hj'
        exact (ih (by omega)).trans (hmono j hj' i)
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hwi i T ht' le_rfl))
      (by positivity)
  have hxt (t : ℕ) (ht' : t ≤ T) : x (t+1) ∈ F := by
    cases t with
    | zero => exact hx
    | succ t => exact (hproj t ht').1
  unfold regret
  apply sub_le_comm.mpr
  apply le_csInf (hne.image _)
  rintro _ ⟨y,hy,rfl⟩
  apply sub_le_comm.mp
  rw [← sum_sub_distrib]
  let P := fun t => ksCap D (W t) - ksPot (W t) (x (t+1)) y +
    a t * (ksDot (m t) (x (t+1)) y - A)
  have hstep (t : ℕ) (htt : t < T) :
      f (t+1) (x (t+1)) - f (t+1) y ≤ P (t+1) - P t + b * U (t+1) := by
    have hx' := hxt t htt.le
    have hh : 1 ≤ t+1 := by omega
    have hg' : HasGradAt (f (t+1)) (g (t+1)) (x (t+1)) := by
      rw [hg t htt]
      exact hdf (t+1) hh htt _ hx'
    refine (ksGrad (hcf (t+1) hh htt) hx' hy hg').trans ?_
    have hw : ∀ i, 0 < Real.sqrt (v (t+1) i) :=
      fun i => Real.sqrt_pos.mpr (hpos t htt i)
    have hη : 0 < α / Real.sqrt ((t+1:ℕ):ℝ) := by positivity
    have hpr := ksProject hconv hx' hw hη (hproj t htt)
    obtain ⟨he,ha',hap,hb'⟩ := hcoef t htt
    have hp' := lt_of_le_of_lt (ksDecay hβ hb hl hl' hp t htt).2 hb
    dsimp only [P]
    rw [he]
    exact ksRound (w := W (t+1)) (z := W t) hp' ha' hap hb' (hm' t htt)
      (fun i => div_pos (hw i) hη) (hdiam.2 _ hx' _ hy) (hmono t htt)
      (hcap _ htt) hpr.1 (hpr.2 y hy)
  refine (ksBaseIneq (T := T) (fun i => f i (x i) - f i y) U P b hstep).trans ?_
  apply add_le_add_left
  have hstart : P 0 = -(β / (1-β)) * A := by
    simp [P, W, ksCap, ksPot, ksDot, ksW, hm, ha0]
  have hstop : P T ≤ A := by
    have hnon : 0 ≤ ksPot (W T) (x (T+1)) y := by
      unfold ksPot W ksW
      positivity
    dsimp only [P]
    rw [haT ht, zero_mul, add_zero]
    exact sub_le_self _ hnon
  rw [hstart]
  calc
    _ ≤ A - -(β / (1-β)) * A := by gcongr
    _ = 1 / (1-β) * A := by field_simp [show 0 < 1-β by linarith]; ring

theorem ksFull5 :
    ∀ (d T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α β₁ β₂ lam : ℝ) (β₁_seq : ℕ → ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (x g m v v_hat : ℕ → Fin d → ℝ),
    ksProblem T F D_inf G_inf f grad_f →
    0 < α → 0 ≤ β₁ → β₁ < 1 → 0 < β₂ → β₂ < 1 →
    0 ≤ lam → lam < 1 →
    (∀ t : ℕ, t < T → β₁_seq (t + 1) = β₁ * lam ^ t) →
    β₁ / Real.sqrt β₂ < 1 →
    IsAMSGradRun T F grad_f α β₂ β₁_seq x g m v v_hat →
    let γ := β₁ / Real.sqrt β₂
    regret f x F T ≤
      (D_inf ^ 2 * Real.sqrt (T : ℝ)) / (α * (1 - β₁)) *
        (∑ i : Fin d, Real.sqrt (v_hat T i)) +
      (β₁ * D_inf ^ 2 * G_inf) / ((1 - β₁) ^ 2 * (1 - lam) ^ 2) +
      (α * Real.sqrt (1 + Real.log (T : ℝ))) /
        ((1 - β₁) ^ 2 * (1 - γ) * Real.sqrt (1 - β₂)) *
        (∑ i : Fin d, gradCoordNorm g T i) := by
  intro d T F D G α β b l p f df x g m v w hf ha hβ hb hb0 hb1 hl hl' hp hh hs γ
  obtain ⟨hx, hm, hv, hw, hs⟩ := hs
  have hT : 1 ≤ T := hf.2.1
  have hG : 0 ≤ G := hf.2.2.2.2.2.1
  have hβ' : 0 < 1-β := sub_pos.mpr hb
  have hb' : 0 < 1-b := sub_pos.mpr hb1
  have hγ : 0 ≤ γ := div_nonneg hβ (Real.sqrt_nonneg _)
  have hγ' : 0 < 1-γ := sub_pos.mpr hh
  have hmono (t : ℕ) (ht : t < T) (i : Fin d) : ksW α w t i ≤ ksW α w (t+1) i := by
    have he : w t i ≤ w (t+1) i := by
      rw [(hs t ht).2.2.2.1 i]
      exact le_max_left _ _
    rw [ksW, ksW, div_div_eq_mul_div, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ha.le
    exact mul_le_mul (Real.sqrt_le_sqrt he)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ t)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcommon := ksCommon hf ha hβ hb hl hl' hp hx hm
    (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2.1)
    (fun t ht => (hs t ht).2.2.2.2.1) hmono (fun t ht => (hs t ht).2.2.2.2.2)
  have hams := ksAMS hT ha hβ hb hb0 hb1 hm hv hw (ksDecay hβ hb hl hl' hp)
    (fun t ht => (hs t ht).2.1) (fun t ht => (hs t ht).2.2.1)
    (fun t ht => (hs t ht).2.2.2.1) (fun t ht => (hs t ht).2.2.2.2.1)
  refine hcommon.trans (add_le_add ?_ ?_)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hcap : 1/(1-β) * ksCap D (ksW α w T) =
        (D^2 * Real.sqrt (T:ℝ) / (α * (1-β)) * (∑ i, Real.sqrt (w T i))) / 2 := by
      simp only [ksCap, ksW, div_div_eq_mul_div, ← sum_div, ← sum_mul]
      field_simp
    rw [hcap]
    exact half_le_self (by positivity)
  · refine (mul_le_mul_of_nonneg_left hams (by positivity : 0 ≤ 1/(1-β))).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun i _ => Real.sqrt_nonneg _))
    have he : 1/(1-β) * (α * Real.sqrt (1+Real.log (T:ℝ)) / ((1-β)*Real.sqrt (1-b))) =
        α * Real.sqrt (1+Real.log (T:ℝ)) / ((1-β)^2*Real.sqrt (1-b)) := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sq_nonneg _) (by linarith : 1-γ ≤ 1))
        (Real.sqrt_nonneg _))

theorem prove_claim_5 : claim_5 := by
  intro d T F D G α β b l p f df x g m v w hf
  exact ksFull5 d T F D G α β b l p f df x g m v w (ksForget hf)

-- [REPAIR] L279-284 omits the left side of the display. We supply R_T ≤ as in the theorem L265-277 which it specializes. L268 quantifies the coordinate i, with j a bound summation index.
-- [REPAIR] L269 follows from the exact second-moment recurrence, so it needs no extra premise. We keep the printed terminal step size in L268 and use that condition at T only.

theorem ksFull7 :
    ∀ (d T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α β₁ lam ζ : ℝ) (β₁_seq β₂_seq : ℕ → ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (x g m v : ℕ → Fin d → ℝ),
    ksProblem T F D_inf G_inf f grad_f →
    0 < α → 0 ≤ β₁ → β₁ < 1 → 0 ≤ lam → lam < 1 → 0 < ζ →
    (∀ t : ℕ, t < T → β₁_seq (t + 1) = β₁ * lam ^ t) →
    (∀ t : ℕ, t < T → β₂_seq (t + 1) = 1 - 1 / ((t + 1 : ℕ) : ℝ)) →
    IsAdamNCRun T F grad_f α β₁_seq β₂_seq x g m v →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
      (1 / (α / Real.sqrt (T : ℝ))) *
        Real.sqrt (∑ j ∈ Finset.Icc 1 t,
          (∏ l ∈ Finset.Icc (j + 1) t, β₂_seq l) * (1 - β₂_seq j) * (g j i) ^ 2) ≥
      (1 / ζ) * Real.sqrt (∑ j ∈ Finset.Icc 1 t, (g j i) ^ 2)) →
    regret f x F T ≤
      (D_inf ^ 2 / (2 * α * (1 - β₁))) * (∑ i : Fin d, gradCoordNorm g T i) +
      (β₁ * D_inf ^ 2 * G_inf) / ((1 - β₁) ^ 2 * (1 - lam) ^ 2) +
      (2 * ζ / (1 - β₁) ^ 3) * (∑ i : Fin d, gradCoordNorm g T i) := by
  intro d T F D G α β l ζ p q f df x g m v hf ha hβ hb hl hl' hz hp hq hr hc
  obtain ⟨hx, hm, hv, hstep⟩ := hr
  have hp' := ksDecay hβ hb hl hl' hp
  have hm' := fun t ht => (hstep t ht).2.1
  have hv' := fun t ht => (hstep t ht).2.2.1
  have hpos := fun t ht => (hstep t ht).2.2.2.1
  obtain ⟨hw, hcost⟩ := ksNC hf.1 hf.2.1 ha hβ hb hz hm hv hp' hq hm' hv' hpos hc
  have hmono : ∀ t < T, ∀ i, ksW α v t i ≤ ksW α v (t+1) i := by
    intro t ht i
    rw [hw t ht.le, hw (t+1) ht]
    apply div_le_div_of_nonneg_right _ ha.le
    apply Real.sqrt_le_sqrt
    rw [sum_Icc_succ_top (by omega : 1 ≤ t+1)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hr' := ksCommon hf ha hβ hb hl hl' hp hx hm (fun t ht => (hstep t ht).1)
    hm' hpos hmono (fun t ht => (hstep t ht).2.2.2.2)
  have hb' := sub_pos.mpr hb
  refine hr'.trans (add_le_add ?_ ?_)
  · have hG : 0 ≤ G := hf.2.2.2.2.2.1
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
    simp only [ksCap, hw T le_rfl, ← Finset.sum_div]
    field_simp
  · refine (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 1 / (1-β))).trans_eq ?_
    field_simp

theorem prove_claim_7 : claim_7 := by
  intro d T F D G α β l ζ p q f df x g m v hf
  exact ksFull7 d T F D G α β l ζ p q f df x g m v (ksForget hf)

end Sub.S11075
