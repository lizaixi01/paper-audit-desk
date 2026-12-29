import Mathlib
import Audit.A10265
import Audit.A10265s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s28

open Audit.A10265 Audit.A10265s28 Filter Set MeasureTheory
open scoped Topology

private noncomputable def kernel28 (s z : ℝ) := 1 / (z^2 * (s-z))

private noncomputable def clock28 (s x y : ℝ) := ∫ v in x..y, kernel28 s v

private theorem inc28 {s z : ℝ} (hz : z ∈ Ioo 0 s) : 0 < kernel28 s z :=
  one_div_pos.mpr (mul_pos (pow_pos hz.1 _) (sub_pos.mpr hz.2))

private theorem dClock28 {s x z : ℝ} (hx : x ∈ Ioo 0 s) (hz : z ∈ Ioo 0 s) :
    HasDerivAt (clock28 s x) (kernel28 s z) z := by
  have c : ContinuousOn (kernel28 s) (Ioo 0 s) := by
    intro u hu
    have h : u ^ 2 * (s - u) ≠ 0 := (mul_pos (pow_pos hu.1 _) (sub_pos.mpr hu.2)).ne'
    have hd : Continuous (fun v : ℝ => v ^ 2 * (s - v)) := by fun_prop
    have a : ContinuousAt (kernel28 s) u := continuousAt_const.div hd.continuousAt h
    exact a.continuousWithinAt
  have sub : uIcc x z ⊆ Ioo 0 s := ordConnected_Ioo.uIcc_subset hx hz
  exact intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioo z hz) (c.continuousAt (isOpen_Ioo.mem_nhds hz))

private theorem inverse28 {s x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < s) :
    ∃ u : ℝ → ℝ, solvesLargeDepthField 3 s 3 u (clock28 s x y) x y := by
  let D := Ioo 0 s
  let F := clock28 s x
  have hx' : x ∈ D := ⟨hx,hxy.trans hy⟩
  have hy' : y ∈ D := ⟨hx.trans hxy,hy⟩
  have c : ContinuousOn F D := fun _ hz => (dClock28 hx' hz).continuousAt.continuousWithinAt
  have mono : StrictMonoOn F D := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) c ?_
    intro z hz
    have dz := dClock28 hx' (interior_subset hz)
    exact dz.deriv.symm ▸ inc28 (interior_subset hz)
  let T := F '' D
  let u := Function.invFunOn F D
  have left : ∀ z ∈ D, u (F z) = z := fun _ hz => mono.injOn.leftInvOn_invFunOn hz
  have right : ∀ r ∈ T, u r ∈ D ∧ F (u r) = r := by
    rintro _ ⟨z,hz,rfl⟩
    rw [left z hz]
    exact ⟨hz,rfl⟩
  have hm : StrictMonoOn u T := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab
    rw [left a ha,left b hb]
    exact (mono.lt_iff_lt ha hb).mp hab
  have openT : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨a,ha,az⟩ := exists_between hz.1
    obtain ⟨b,zb,hb⟩ := exists_between hz.2
    have aD : a ∈ D := ⟨ha,az.trans hz.2⟩
    have bD : b ∈ D := ⟨hz.1.trans zb,hb⟩
    exact mem_of_superset (Icc_mem_nhds (mono aD hz az) (mono hz bD zb))
      (isPreconnected_Ioo.intermediate_value aD bD c)
  have fx : F x = 0 := by simp [F,clock28]
  have hT := isPreconnected_Ioo.intermediate_value hx' hy' c
  rw [fx] at hT
  refine ⟨u,fx ▸ (mono hx' hy' hxy).le,by rw [← fx];exact left _ hx',left _ hy',?_⟩
  intro r hr
  have rt : r ∈ T := hT hr
  have ud : u r ∈ D := (right r rt).1
  have cont : ContinuousAt u r := by
    apply hm.continuousAt_of_image_mem_nhds (openT.mem_nhds rt)
    show Function.invFunOn F D '' F '' D ∈ 𝓝 (u r)
    rw [mono.injOn.invFunOn_image (Subset.refl D)]
    exact isOpen_Ioo.mem_nhds ud
  have d : HasDerivAt u (kernel28 s (u r))⁻¹ r :=
    (dClock28 hx' ud).of_local_left_inverse cont (inc28 ud).ne'
      (Filter.eventually_of_mem (openT.mem_nhds rt) fun v hv => (right v hv).2)
  convert d.hasDerivWithinAt using 1
  simp only [kernel28,one_div,inv_inv,Nat.cast_ofNat]
  ring

private theorem toIntegral28 (h : Audit.A10265s28.claim_1) : Audit.A10265.claim_28 := by
  intro τ s x y N _ _ hx hxy hy
  obtain ⟨u,hu⟩ := inverse28 hx hxy hy
  have pos : 0 < y * (x - s) / (x * (y - s)) :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (hx.trans hxy) (sub_neg.mpr (hxy.trans hy)))
      (mul_neg_of_pos_of_neg hx (sub_neg.mpr hy))
  have t := h 3 s x y _ 3 u (by norm_num) (hx.trans (hxy.trans hy)) (by norm_num)
    hx.ne' (hx.trans hxy).ne' (hxy.trans hy).ne hy.ne pos hu
  change τ / N * clock28 s x y = time17 τ s x y N
  rw [t]
  unfold time17 integratedLargeDepthTime factor17
  push_cast
  ring

private noncomputable def travel28 (s z : ℝ) :=
  Real.log (z/(z-s))/s^2 - 1/(s*z)

private theorem diff28 {s x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxs : x ≠ s) (hys : y ≠ s) :
    factor17 s x y = travel28 s y - travel28 s x := by
  have vx := sub_ne_zero.mpr hxs
  have vy := sub_ne_zero.mpr hys
  have e : y*(x-s)/(x*(y-s)) = (y/(y-s))/(x/(x-s)) := by
    field_simp
  rw [factor17,e,Real.log_div (div_ne_zero hy vy) (div_ne_zero hx vx)]
  unfold travel28
  ring

private theorem travelIn28 (h : Audit.A10265.claim_28) {s z : ℝ} (hz : z ∈ Ioo 0 s) :
    HasDerivAt (travel28 s) (kernel28 s z) z := by
  obtain ⟨x,hx,hxz⟩ := exists_between hz.1
  have xD : x ∈ Ioo 0 s := ⟨hx,hxz.trans hz.2⟩
  have c := (dClock28 xD hz).add_const (travel28 s x)
  apply c.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hxz hz.2] with y hy
  have a := h 3 s x y 3 (by norm_num) (by norm_num) hx hy.1 hy.2
  change (3 : ℝ) / (↑(3 : ℕ)) * clock28 s x y = _ at a
  unfold time17 at a
  rw [diff28 hx.ne' (hx.trans hy.1).ne' xD.2.ne hy.2.ne] at a
  have eq := mul_left_cancel₀ (by norm_num : (3 : ℝ) / (↑(3 : ℕ)) ≠ 0) a
  exact (sub_add_cancel _ _).symm.trans (congrArg (· + travel28 s x) eq.symm)

private noncomputable def fold28 (s z : ℝ) := s*z/(2*z-s)

private theorem travelFold28 {s z : ℝ} (hs : 0 < s) (hz : z ≠ 0) (hzs : z ≠ s)
    (hd : 2*z-s ≠ 0) :
    travel28 s z = travel28 s (fold28 s z) + 2/s^2 - 2/(s*z) := by
  have hd' : z*2-s ≠ 0 := by rwa [mul_comm z]
  have k : z-s ≠ 0 := sub_ne_zero.mpr hzs
  have f : fold28 s z - s = -(s*(z-s)/(2*z-s)) := by
    unfold fold28
    field_simp [hd]
    ring
  have q : fold28 s z / (fold28 s z - s) = -(z/(z-s)) := by
    rw [f]
    unfold fold28
    field_simp [hd]
  unfold travel28
  rw [q,Real.log_neg_eq_log]
  unfold fold28
  field_simp
  ring

private theorem travelAll28 (h : Audit.A10265.claim_28) {s z : ℝ}
    (hs : 0 < s) (hz : z ≠ 0) (hzs : z ≠ s) :
    HasDerivAt (travel28 s) (kernel28 s z) z := by
  by_cases hzD : z ∈ Ioo 0 s
  · exact travelIn28 h hzD
  have hw : z < 0 ∨ s < z := by
    rw [mem_Ioo] at hzD
    rcases hz.lt_or_gt with p|p
    · exact .inl p
    · exact .inr (lt_of_le_of_ne (not_lt.mp (fun w => hzD ⟨p,w⟩)) hzs.symm)
  have hd : 2*z - s ≠ 0 := by rcases hw with a|a <;> linarith
  have hu : fold28 s z ∈ Ioo 0 s := by
    unfold fold28
    rcases hw with a|a
    · have b : 2*z-s < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs a) b,
        (div_lt_iff_of_neg b).mpr (by nlinarith)⟩
    · have b : 0 < 2*z-s := by linarith
      exact ⟨div_pos (mul_pos hs (hs.trans a)) b,(div_lt_iff₀ b).mpr (by nlinarith)⟩
  have df : HasDerivAt (fold28 s) ((s*(2*z-s)-s*z*2)/(2*z-s)^2) z := by
    unfold fold28
    simpa [Pi.div_def] using ((hasDerivAt_id' z).const_mul s).div
      (((hasDerivAt_id' z).const_mul 2).sub_const s) hd
  have dg := ((travelIn28 h hu).comp z df).add_const (2/s^2)
  have dc := (hasDerivAt_const z (2:ℝ)).div ((hasDerivAt_id' z).const_mul s) (mul_ne_zero hs.ne' hz)
  have dv : kernel28 s (fold28 s z) * ((s*(2*z-s)-s*z*2)/(2*z-s)^2)
      + 2*s/(s*z)^2 = kernel28 s z := by
    have hd2 : z*2-s ≠ 0 := by rwa [mul_comm z]
    have e : s - fold28 s z = s*(z-s)/(2*z-s) := by
      unfold fold28
      field_simp [hd]
      ring
    have nz : z-s ≠ 0 := sub_ne_zero.mpr hzs
    unfold kernel28
    rw [e,show s-z = -(z-s) by ring]
    unfold fold28
    field_simp [hd]
    ring
  have d := dg.sub dc
  simp only [zero_mul,mul_one,zero_sub,neg_div,sub_neg_eq_add,dv] at d
  apply d.congr_of_eventuallyEq
  have hd' : Continuous (fun w : ℝ => 2*w-s) := by fun_prop
  filter_upwards [eventually_ne_nhds hz,eventually_ne_nhds hzs,
    hd'.continuousAt.eventually_ne hd] with w a b c
  exact travelFold28 hs a b c

private theorem nz28 {f g : ℝ → ℝ} {t : ℝ} (hf : f 0 ≠ 0)
    (hg : ContinuousOn g (Icc 0 t))
    (hd : ∀ z ∈ Icc 0 t, HasDerivWithinAt f (f z * g z) (Icc 0 t) z)
    (x : ℝ) (hx : x ∈ Icc 0 t) : f x ≠ 0 := by
  have cf : ContinuousOn f (Icc 0 t) := fun v hv => (hd v hv).continuousWithinAt
  let F (r : ℝ) := ∫ v in (0:ℝ)..r, g v
  have incl : Icc 0 x ⊆ Icc 0 t := Icc_subset_Icc le_rfl hx.2
  have gin : IntervalIntegrable g volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1]
    exact hg.mono incl
  have cF : ContinuousOn F (Icc 0 x) := by
    rw [← uIcc_of_le hx.1]
    exact intervalIntegral.continuousOn_primitive_interval' gin left_mem_uIcc
  let w : ℝ → ℝ := f * (fun r => Real.exp (-F r))
  have cw : ContinuousOn w (Icc 0 x) := (cf.mono incl).mul (Real.continuous_exp.comp_continuousOn cF.neg)
  have dw (r : ℝ) (hr : r ∈ Ioo 0 x) : HasDerivAt w ((fun _ : ℝ => (0 : ℝ)) r) r := by
    have hm := Icc_mem_nhds hr.1 (hr.2.trans_le hx.2)
    have cm : Icc 0 t ∈ 𝓝 r := hm
    have cr := hg.continuousAt cm
    have gr : IntervalIntegrable g volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1.le]
      exact hg.mono (Icc_subset_Icc le_rfl (hr.2.le.trans hx.2))
    have hI : HasDerivAt F (g r) r :=
      intervalIntegral.integral_hasDerivAt_right gr
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self)
          r ⟨hr.1,hr.2.trans_le hx.2⟩) cr
    have d := (hd r (mem_of_mem_nhds cm)).hasDerivAt cm
    convert d.mul hI.neg.exp using 1
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 cw dw
    (intervalIntegrable_const (μ := volume))
  have e : w x = w 0 := by
    apply sub_eq_zero.mp
    rw [← eq]
    simp
  intro z
  exact (mul_ne_zero hf (Real.exp_pos (-F 0)).ne') (e.symm.trans (by simp [w,z]))

private theorem toFlow28 (h : Audit.A10265.claim_28) : Audit.A10265s28.claim_1 := by
  intro τ s x y t N u hτ hs hN hx hy hxs hys _ path
  obtain ⟨ht,h0,hty,hd⟩ := path
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have cu : ContinuousOn u (Icc 0 t) := fun z hz => (hd z hz).continuousWithinAt
  have uz : ∀ z ∈ Icc 0 t, u z ≠ 0 := by
    refine nz28 (f := u) (g := fun r => (N:ℝ)*u r*(s-u r)/τ) (h0 ▸ hx) ?_ ?_
    · exact ((continuousOn_const.mul cu).mul (continuousOn_const.sub cu)).div_const τ
    intro r hr
    convert hd r hr using 1
    ring
  have us : ∀ z ∈ Icc 0 t, u z ≠ s := by
    have e : ∀ z ∈ Icc 0 t, u z - s ≠ 0 := by
      refine nz28 (f := fun r => u r - s) (g := fun r => -(N:ℝ)*(u r)^2/τ)
        (sub_ne_zero.mpr (by rwa [h0])) ?_ ?_
      · exact (continuousOn_const.mul (cu.pow _)).div_const τ
      intro r hr
      convert (hd r hr).sub_const s using 1
      ring
    exact fun z hz => sub_ne_zero.mp (e z hz)
  let w := travel28 s ∘ u
  have dw (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivWithinAt w ((N:ℝ)/τ) (Icc 0 t) r := by
    have hz := uz r hr
    have hw := us r hr
    have hz' := sub_ne_zero.mpr (Ne.symm hw)
    have d := (travelAll28 h hs hz hw).comp_hasDerivWithinAt r (hd r hr)
    convert d using 1
    unfold kernel28
    field_simp
  have cw : ContinuousOn w (Icc 0 t) := fun r hr => (dw r hr).continuousWithinAt
  have iw := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (N:ℝ)/τ) ht cw
    (fun r hr => (dw r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (intervalIntegrable_const (μ := volume))
  simp only [w,Function.comp_apply,h0,hty,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at iw
  have e : integratedLargeDepthTime τ s x y N = τ / (N:ℝ) * factor17 s x y := by
    unfold integratedLargeDepthTime factor17
    ring
  rw [e,diff28 hx hy hxs hys,← iw]
  field_simp

theorem solution : Audit.A10265.claim_28 ↔ Audit.A10265s28.claim_1 :=
  ⟨toFlow28,toIntegral28⟩

end Sub.S10265s28
