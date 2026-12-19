import Mathlib
import Audit.A2568

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8340

open Audit.A2568

open Complex MvPolynomial
-- The logarithmic derivative on a coordinate line is controlled
-- by the sign of its imaginary part on the upper half-plane.
open Filter Set Metric
open scoped Topology ComplexConjugate

variable {g:ℂ → ℂ} {x:ℝ} {w:ℂ}

theorem realPartBound (ha : ∀ w:ℂ, ‖w‖ ≤ 1 → AnalyticAt ℂ g w)
    (hb : ∀ w:ℂ, ‖w‖ = 1 → (g w).re ≤ 0) : (g 0).re ≤ 0 := by
  have h:DifferentiableOn ℂ (exp ∘ g) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact (ha z hz).cexp.differentiableAt.differentiableWithinAt
  have hl (z:ℂ) (hz : z ∈ frontier (ball (0:ℂ) 1)) : ‖(exp ∘ g) z‖ ≤ 1 := by
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hz
    rw [Function.comp_apply,norm_exp,Real.exp_le_one_iff]
    exact hb z hz
  have hs := norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.diffContOnCl_ball (Subset.refl _)) hl (subset_closure (mem_ball_self zero_lt_one))
  rwa [Function.comp_apply,norm_exp,Real.exp_le_one_iff] at hs

theorem diskDenom (hx : |x| < 1) (hw : ‖w‖ ≤ 1) : 1-(x:ℂ)*w ≠ 0 := by
  have ht : ‖(x:ℂ)*w‖ < 1 := by
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg x) hw).trans_lt hx
  exact sub_ne_zero.mpr fun e => ht.ne (by rw [← e,norm_one])

noncomputable def slopeKernel (g:ℂ → ℂ) (x:ℝ) (w:ℂ) :=
  dslope g (x:ℂ) w - (g w-g x)*w/(1-(x:ℂ)*w)

theorem kernelAnalytic (ha : ∀ w:ℂ, ‖w‖ ≤ 1 → AnalyticAt ℂ g w)
    (hx : |x| < 1) (hw : ‖w‖ ≤ 1) : AnalyticAt ℂ (slopeKernel g x) w := by
  have hg := ha w hw
  exact (hg.dslope _).sub (((hg.sub analyticAt_const).mul analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (diskDenom hx hw))

theorem kernelBoundary (hx : |x| < 1) (hr:(g x).im=0) (hw : ‖w‖ = 1) :
    (slopeKernel g x w).re * normSq (w-x) = 2 * ((g w).im*w.im) := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw];norm_num)
  have hs : w ≠ (x:ℂ) := by
    intro he
    rw [he,norm_real,Real.norm_eq_abs] at hw
    exact hx.ne hw
  have hp : 0 < normSq (w-x) := normSq_pos.mpr (sub_ne_zero.mpr hs)
  have hh : 1-(x:ℂ)*w = conj (w-x)*w := by
    rw [map_sub,conj_ofReal,sub_mul,mul_comm (conj w),mul_conj,
      ← Complex.sq_norm,hw]
    norm_num
  rw [slopeKernel,dslope_of_ne g hs,slope_def_field,hh,mul_div_mul_right _ _ hn,
    sub_re,div_re,div_re,normSq_conj,conj_re,
    conj_im,sub_im,hr,sub_im,ofReal_im]
  field_simp
  ring

theorem diskInequality (ha : ∀ w:ℂ, ‖w‖ ≤ 1 → AnalyticAt ℂ g w)
    (hs : ∀ w:ℂ, ‖w‖ = 1 → (g w).im*w.im ≤ 0)
    {t:ℝ} (ht : 0 < t) (ht' : t < 1)
    (h₀:(g 0).im=0) (hx:(g (-(t:ℂ))).im=0) :
    (g 0).re ≤ (g (-(t:ℂ))).re ∧
    (1+t)^2*((g 0).re-(g (-(t:ℂ))).re) ≤ t * (deriv g 0).re := by
  have hv : |-t| < 1 := by rwa [abs_neg,abs_of_pos ht]
  have hz : |(0:ℝ)| < 1 := by norm_num
  have hp (w:ℂ) (hw : ‖w‖ = 1) : (slopeKernel g (-t) w).re ≤ 0 := by
    have hb := kernelBoundary (g:=g) hv (by simpa using hx) hw
    have hn : w - ((-t:ℝ):ℂ) ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,norm_real,Real.norm_eq_abs] at hw
      exact hv.ne hw
    exact le_of_mul_le_mul_right (by rw [zero_mul,hb];linarith [hs _ hw])
      (normSq_pos.mpr hn)
  have h₁ := realPartBound (g:=slopeKernel g (-t)) (fun _ => kernelAnalytic ha hv) hp
  let G (w:ℂ) := (((1+t)^2:ℝ):ℂ)*slopeKernel g (-t) w - slopeKernel g 0 w
  have hg (w:ℂ) : (G w).re =
      (1+t)^2*(slopeKernel g (-t) w).re - (slopeKernel g 0 w).re := by
    simp only [G,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have h₂:(G 0).re ≤ 0 := by
    apply realPartBound
    · intro w hw
      exact (analyticAt_const.mul (kernelAnalytic ha hv hw)).sub (kernelAnalytic ha hz hw)
    intro w hw
    have hleft := kernelBoundary (g:=g) hv (by simpa using hx) hw
    have hright := kernelBoundary (g:=g) hz (by simpa using h₀) hw
    simp only [ofReal_zero,sub_zero,← Complex.sq_norm,hw,one_pow,mul_one] at hright
    have hnorm : normSq (w-((-t:ℝ):ℂ)) ≤ (1+t)^2 := by
      rw [← Complex.sq_norm]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [hw,norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ht] using
        norm_sub_le w ((-t:ℝ):ℂ)
    rw [hg,sub_nonpos]
    exact (mul_le_mul_of_nonpos_right hnorm (hp w hw)).trans_eq
      ((mul_comm _ _).trans (hleft.trans hright.symm))
  have hkernel:(slopeKernel g (-t) 0).re =
      ((g 0).re-(g (-(t:ℂ))).re)/t := by
    have hh:(0:ℂ) ≠ -(t:ℂ) := by simp [ht.ne']
    rw [slopeKernel,ofReal_neg,dslope_of_ne _ hh,slope_def_field,
      zero_sub,neg_neg,mul_zero,zero_div,sub_zero,div_ofReal_re,sub_re]
  rw [hkernel] at h₁
  rw [hg,hkernel,show slopeKernel g 0 0 = deriv g 0 by simp [slopeKernel,dslope_same],sub_nonpos] at h₂
  rw [← mul_div_assoc,div_le_iff₀ ht,mul_comm (deriv g 0).re] at h₂
  rw [div_le_iff₀ ht,zero_mul,sub_nonpos] at h₁
  exact ⟨h₁,h₂⟩

noncomputable def diskPoint (d t:ℝ) (w:ℂ) :=
  (d:ℂ) * ((1+(t:ℂ)*w)/(1-(t:ℂ)*w))^2

theorem diskPointMaps {d t:ℝ} (hd : 0 < d) (ht : 0 < t) (ht' : t < 1)
    (hw : ‖w‖ ≤ 1) :
    (∃ b:ℝ, 0 < b ∧ (diskPoint d t w).im = b*w.im) ∧
    ((diskPoint d t w).im = 0 → 0 ≤ (diskPoint d t w).re) := by
  let u := (t:ℂ)*w
  let v := (1+u)/(1-u)
  have hu : ‖u‖ < 1 := by
    rw [show u=(t:ℂ)*w from rfl,norm_mul,norm_real,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le hw).trans_lt ht'
  have hne : 1-u ≠ 0 := sub_ne_zero.mpr fun h => hu.ne (by rw [← h,norm_one])
  have hp := normSq_pos.mpr hne
  have hv : 0 < v.re := by
    have hh : normSq u < 1 := by rw [← Complex.sq_norm];nlinarith [norm_nonneg u]
    rw [normSq_apply] at hh
    unfold v
    rw [div_re,← add_div]
    apply div_pos _ hp
    simp only [add_re,sub_re,add_im,sub_im,
      one_re,one_im]
    nlinarith
  have hi : v.im = (2*t/normSq (1-u))*w.im := by
    have he : u.im = t*w.im := by simp [u,mul_im]
    unfold v
    rw [div_im,add_re,add_im,sub_im,sub_re,
      one_re,one_im,he]
    ring
  change (∃ b:ℝ, 0 < b ∧ ((d:ℂ)*v^2).im = _) ∧
    (((d:ℂ)*v^2).im = 0 → 0 ≤ ((d:ℂ)*v^2).re)
  simp only [sq,mul_im,mul_re,ofReal_im,ofReal_re,
    zero_mul,add_zero,sub_zero]
  constructor
  · exact ⟨d*2*v.re*(2*t/normSq (1-u)),by positivity,by rw [hi];ring⟩
  intro h
  have hh : v.im=0 := by
    have he:(d*2*v.re)*v.im=0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  rw [hh]
  nlinarith [mul_pos hd (mul_pos hv hv)]

theorem diskPointZero (d t:ℝ) : diskPoint d t 0 = (d:ℂ) := by simp [diskPoint]

theorem diskPointAt (d t:ℝ) :
    diskPoint d t (-t) = ((d * ((1-t^2)/(1+t^2))^2:ℝ):ℂ) := by
  simp only [diskPoint,ofReal_mul,ofReal_div,
    ofReal_sub,ofReal_one,ofReal_add,mul_neg,sub_neg_eq_add,
    ← sub_eq_add_neg,sq]

theorem diskPointAnalytic (d:ℝ) {t:ℝ} (ht : 0 < t) (ht' : t < 1) (hw : ‖w‖ ≤ 1) :
    AnalyticAt ℂ (diskPoint d t) w := by
  have hp:AnalyticAt ℂ (fun z => (t:ℂ)*z) w := analyticAt_const.mul analyticAt_id
  have hden := diskDenom (x:=t) (by rwa [abs_of_pos ht]) hw
  exact analyticAt_const.mul (((analyticAt_const.add hp).div (analyticAt_const.sub hp) hden).pow 2)

theorem diskPointDerivative (d t:ℝ) :
    HasDerivAt (diskPoint d t) (((4*d*t:ℝ):ℂ)) 0 := by
  have hh := (hasDerivAt_id' (0:ℂ)).const_mul (t:ℂ)
  have hv := (((hh.const_add 1).div (hh.const_sub 1) (by simp)).pow 2).const_mul (d:ℂ)
  convert hv using 1
  · rfl
  push_cast
  simp only [Pi.div_apply,mul_zero,add_zero,sub_zero,div_one,one_pow]
  ring

-- Apply the disk comparison to a squared Cayley transform.
theorem slitInequalities {f:ℂ → ℂ} (ha : ∀ z:ℂ, (z.im=0 → 0 ≤ z.re) → AnalyticAt ℂ f z)
    (hr : ∀ r:ℝ, 0 ≤ r → (f r).im=0)
    (hs : ∀ z:ℂ, (f z).im*z.im ≤ 0) {d:ℝ} (hd : 0 < d) :
    (f d).re ≤ (f 0).re ∧ (f d).re ≤ (f 0).re+d*(deriv f d).re := by
  let x (t:ℝ) := d*((1-t^2)/(1+t^2))^2
  let y (t:ℝ) := (f (x t)).re
  have hx (t) : 0 ≤ x t := by unfold x;positivity
  have hcont:Continuous x := by
    unfold x
    fun_prop (disch:=intro;positivity)
  have hy:Continuous y := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hv := (ha (x t) (by simp [hx])).continuousAt
    have ht:ContinuousAt (f ∘ ofReal) (x t) := hv.comp continuous_ofReal.continuousAt
    have hh:ContinuousAt ((f ∘ ofReal) ∘ x) t := ht.comp hcont.continuousAt
    exact continuous_re.continuousAt.comp hh
  have hf:HasDerivAt f (deriv f d) (d:ℂ) :=
    (ha _ (by simp [hd.le])).differentiableAt.hasDerivAt
  have hh (t:ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (f d).re ≤ y t ∧
      (1+t)^2*((f d).re-y t) ≤ t*((deriv f d).re*(4*d*t)) := by
    let G := f ∘ diskPoint d t
    have hg (z:ℂ) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ G z :=
      (ha _ (diskPointMaps hd ht.1 ht.2 hz).2).comp (diskPointAnalytic _ ht.1 ht.2 hz)
    have him (z:ℂ) (hz : ‖z‖=1) : (G z).im*z.im ≤ 0 := by
      obtain ⟨b,hb,he⟩ := (diskPointMaps hd ht.1 ht.2 hz.le).1
      have hw := hs (diskPoint d t z)
      rw [he,mul_left_comm] at hw
      exact nonpos_of_mul_nonpos_right hw hb
    have h₀:G 0 = f d := by unfold G;rw [Function.comp_apply,diskPointZero]
    have hx' : G (-(t:ℂ)) = f (x t) := by unfold G;rw [Function.comp_apply,diskPointAt]
    have ht' : deriv G 0 = deriv f d * (((4*d*t:ℝ):ℂ)) := by
      have hv:HasDerivAt f (deriv f d) (diskPoint d t 0) := by rw [diskPointZero];exact hf
      exact (hv.comp 0 (diskPointDerivative d t)).deriv
    have hu := diskInequality hg him ht.1 ht.2 (by rw [h₀];exact hr d hd.le)
      (by rw [hx'];exact hr _ (hx _))
    rw [h₀,hx',ht',mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at hu
    exact hu
  have hclosed:IsClosed {t:ℝ | (f d).re ≤ y t ∧
      (1+t)^2*((f d).re-y t) ≤ t*((deriv f d).re*(4*d*t))} :=
    (isClosed_le (continuous_const (y:=(f d).re)) hy).inter
      (isClosed_le (show Continuous (fun t:ℝ => (1+t)^2*((f d).re-y t)) by fun_prop)
        (show Continuous (fun t:ℝ => t*((deriv f d).re*(4*d*t))) by fun_prop))
  have ht := closure_minimal (s:=Ioo (0:ℝ) 1) (fun t ht => hh t ht) hclosed
    (show (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) by rw [closure_Ioo zero_ne_one];simp)
  rw [Set.mem_ofPred_eq] at ht
  have hv : y 1 = (f 0).re := by simp [y,x]
  rw [hv] at ht
  exact ⟨ht.1,by linarith [ht.2]⟩

variable {m:ℕ} {p:Multi m} {z:RV m} {i j:Fin m}

theorem strictOrZero (hp : realStable p) {u:Vec m} (hu : upper u) (i:Fin m) :
    let L := eval₂ ofRealHom u (pderiv i p) /
      eval₂ ofRealHom u p
    L = 0 ∨ L.im < 0 := by
  let P := linearSlice14 i u p
  have he (q:Multi m) : (linearSlice14 i u q).eval (u i) =
      eval₂ ofRealHom u q := by simp [sliceEval14]
  have hn:P.eval (u i) ≠ 0 := by unfold P;rw [he];exact hp _ hu
  have hv:P ≠ 0 := fun h => hn (by simp [h])
  have hr (r:ℂ) (hr : r ∈ P.roots) : r.im < (u i).im := by
    have hh:P.eval r = 0 := (Polynomial.mem_roots hv).mp hr
    unfold P at hh
    rw [sliceEval14] at hh
    by_contra! hl
    apply hp _ _ hh
    intro k
    by_cases h : k=i
    · subst k;simpa using (hu i).trans_le hl
    simpa [h] using hu k
  have hl := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hn
  have hs := sumNegative14 _ _ hr
  rw [← hl] at hs
  unfold P at hs
  rw [sliceDeriv14,he,he] at hs
  exact hs

theorem upperSign (hp : realStable p) {u:Vec m} (hu : upper u) (i:Fin m) :
    (eval₂ ofRealHom u (pderiv i p) /
      eval₂ ofRealHom u p).im ≤ 0 := by
  rcases strictOrZero hp hu i with h|h
  · rw [h,zero_im]
  exact h.le

theorem nextStable (hp : realStable p) (i:Fin m) :
    realStable (p-pderiv i p) := by
  intro u hu he
  change eval₂Hom ofRealHom u (p-pderiv i p) = 0 at he
  rw [map_sub] at he
  have hv : eval₂ ofRealHom u (pderiv i p) =
      eval₂ ofRealHom u p := (sub_eq_zero.mp he).symm
  have hs := strictOrZero hp hu i
  dsimp only at hs
  rw [hv,div_self (hp _ hu)] at hs
  simp at hs

noncomputable def along (p:Multi m) (z:RV m) (j:Fin m) (w:ℂ) :=
  (linearSlice14 j (fun k => z k) p).eval ((z j:ℂ)+w)

noncomputable def profile (p:Multi m) (z:RV m) (i j:Fin m) (w:ℂ) :=
  along (pderiv i p) z j w / along p z j w

theorem alongConj (p:Multi m) (z:RV m) (j:Fin m) (w:ℂ) :
    along p z j (conj w) = conj (along p z j w) := by
  rw [along,along,← sliceConj35,map_add,conj_ofReal]

theorem profileConj (p:Multi m) (z:RV m) (i j:Fin m) (w:ℂ) :
    profile p z i j (conj w) = conj (profile p z i j w) := by
  rw [profile,profile,alongConj,alongConj,map_div₀]

theorem realAlong (p:Multi m) (z:RV m) (j:Fin m) (t:ℝ) :
    along p z j t = (valR p (z+Pi.single j t):ℂ) := by
  have he:Function.update z j (z j+t) = z+Pi.single j t := by
    funext k
    by_cases h : k=j <;> simp [h]
  rw [along,← ofReal_add,sliceReal35,he]

theorem realProfile (p:Multi m) (z:RV m) (i j:Fin m) (t:ℝ) :
    profile p z i j t = (barrier p i (z+Pi.single j t):ℂ) := by
  rw [profile,realAlong,realAlong,barrier,ofReal_div]

theorem abovePositive (hz : isAbove p z) : 0 < valR p z := by simpa using hz 0 (by simp)

theorem aboveSingle (hz : isAbove p z) (j:Fin m) {t:ℝ} (ht : 0 ≤ t) :
    0 < valR p (z+Pi.single j t) := by
  apply hz
  intro i
  by_cases h : i=j <;> simp [h,ht]

theorem nonzeroAbove (hp : realStable p) (hz : isAbove p z) (j:Fin m)
    (w:ℂ) (hw : w.im=0 → 0 ≤ w.re) : along p z j w ≠ 0 := by
  have hn (u:ℂ) (hu : 0 < u.im) : along p z j u ≠ 0 :=
    sliceUpper35 j p z hp (abovePositive hz).ne' _ (by simpa)
  rcases lt_trichotomy w.im 0 with h|h|h
  · intro h₀
    apply hn (conj w) (by simpa)
    rw [alongConj,h₀,map_zero]
  · have he : w = (w.re:ℂ) := Complex.ext rfl (by simpa)
    rw [he,realAlong]
    exact_mod_cast (aboveSingle hz j (hw h)).ne'
  exact hn w h

theorem upperAlong (hp : realStable p) (hz : isAbove p z) (i j:Fin m)
    (w:ℂ) (hw : 0 < w.im) : (profile p z i j w).im ≤ 0 := by
  let v (t:ℝ) := Function.update (fun k => (z k:ℂ)+t*I) j ((z j:ℂ)+w)
  let F (q:Multi m) (t:ℝ) := eval₂ ofRealHom (v t) q
  have hf (q:Multi m) : F q 0 = along q z j w := by
    unfold F v
    simp [along,sliceEval14]
  have hc (q:Multi m) : Continuous (F q) := by
    apply continuousEval35
    intro k
    by_cases h : k=j <;> simp [v,h] <;> fun_prop
  have hn:F p 0 ≠ 0 := by rw [hf];exact nonzeroAbove hp hz j w (by intro;linarith)
  have ht := ((hc (pderiv i p)).continuousAt.div (hc p).continuousAt hn)
  have hi:Tendsto (fun t => (F (pderiv i p) t/F p t).im) (𝓝[>] (0:ℝ))
      (𝓝 (profile p z i j w).im) := by
    rw [profile,← hf,← hf]
    exact (continuous_im.continuousAt.comp ht).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hi
  filter_upwards [self_mem_nhdsWithin] with t ht'
  apply upperSign hp _ i
  intro k
  have ht : 0 < t := ht'
  by_cases h : k=j <;> simp [v,h,hw,ht]

theorem signAlong (hp : realStable p) (hz : isAbove p z) (i j:Fin m)
    (w:ℂ) : (profile p z i j w).im*w.im ≤ 0 := by
  rcases lt_trichotomy w.im 0 with h|h|h
  · have he := upperAlong hp hz i j (conj w) (by simpa)
    rw [profileConj,conj_im,neg_nonpos] at he
    exact mul_nonpos_of_nonneg_of_nonpos he h.le
  · rw [h,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (upperAlong hp hz i j w h) h.le

theorem analyticProfile (hp : realStable p) (hz : isAbove p z) (i j:Fin m)
    (w:ℂ) (hw : w.im=0 → 0 ≤ w.re) : AnalyticAt ℂ (profile p z i j) w := by
  have ha (q:Multi m) : AnalyticAt ℂ (along q z j) w := by
    unfold along
    have hd:Differentiable ℂ (fun v:ℂ =>
        (linearSlice14 j (fun k => (z k:ℂ)) q).eval ((z j:ℂ)+v)) := by fun_prop
    exact hd.analyticAt w
  exact (ha _).div (ha _) (nonzeroAbove hp hz j w hw)

theorem shiftInequalities : claim_24 := by
  intro m p z hp hz i j d hd
  rcases hd.eq_or_lt with he|he
  · subst d
    simp
  have ht : ∀ r:ℝ, 0 ≤ r → (profile p z i j r).im=0 :=
    fun r _ => by rw [realProfile,ofReal_im]
  have hl := slitInequalities (analyticProfile hp hz i j) ht (signAlong hp hz i j) he
  have hc := (analyticProfile hp hz i j (d:ℂ) (by simp [hd])).differentiableAt.hasDerivAt
  have hr := hc.real_of_complex
  simp_rw [realProfile,ofReal_re] at hr
  rw [← hr.deriv,show profile p z i j 0 = (barrier p i z:ℂ) by simpa using realProfile p z i j 0,
    realProfile,ofReal_re,ofReal_re] at hl
  exact hl

theorem aboveAdd (hz : isAbove p z) {u:RV m} (hu : ∀ i, 0 ≤ u i) :
    isAbove p (z+u) := by
  intro t ht
  rw [add_assoc]
  exact hz _ (fun i => add_nonneg (hu i) (ht i))

theorem barrierDecreases (hp : realStable p) (hz : isAbove p z)
    {u:RV m} (hu : ∀ i, 0 ≤ u i) (i:Fin m) :
    barrier p i (z+u) ≤ barrier p i z := by
  let S (s:Finset (Fin m)) : RV m := ∑ j ∈ s, Pi.single j (u j)
  have hs (s:Finset (Fin m)) (k:Fin m) : S s k = if k ∈ s then u k else 0 := by
    unfold S
    rw [Finset.sum_apply,Finset.sum_pi_single]
  have ht (s:Finset (Fin m)) : barrier p i (z+S s) ≤ barrier p i z := by
    induction s using Finset.induction with
    | empty => simp [S]
    | @insert j s hj ih =>
      have hh : ∀ k, 0 ≤ S s k := fun k => by rw [hs];split;exact hu _;exact le_rfl
      have he : z+S (insert j s) = z+S s+Pi.single j (u j) := by
        unfold S
        rw [Finset.sum_insert hj]
        abel
      rw [he]
      exact (shiftInequalities _ _ _ hp (aboveAdd hz hh) i j _ (hu j)).1.trans ih
  have he:S Finset.univ = u := by funext k;rw [hs,ite_eq_left (Finset.mem_univ _)]
  simpa only [he] using ht Finset.univ

theorem keepAbove : claim_25 := by
  intro m p z i hp hz hi t ht
  have hv := (barrierDecreases hp hz ht i).trans_lt hi
  rw [barrier,div_lt_iff₀ (hz _ ht),one_mul] at hv
  rw [valR,map_sub]
  exact sub_pos.mpr hv

theorem alongDerivative (p:Multi m) (z:RV m) (j:Fin m) (d:ℝ) :
    HasDerivAt (fun t:ℝ => valR p (z+Pi.single j t))
      (valR (pderiv j p) (z+Pi.single j d)) d := by
  let q := linearSlice14 j (fun k => (z k:ℂ)) p
  have hh := (q.hasDerivAt ((z j:ℂ)+d)).comp (d:ℂ)
    ((hasDerivAt_id' (d:ℂ)).const_add (z j:ℂ))
  have hc:HasDerivAt (along p z j) (along (pderiv j p) z j (d:ℂ)) (d:ℂ) := by
    unfold q at hh
    rw [sliceDeriv14,mul_one] at hh
    exact hh
  have ht := hc.real_of_complex
  simp_rw [realAlong,ofReal_re] at ht
  exact ht

theorem updateEstimate {a x y w r d:ℝ} (ha : 0 < a) (hd : 0 < d)
    (hy : y/a ≤ 1-1/d) (hx : x/a ≤ r) (ht : x/a ≤ r+d*((w*a-x*y)/a^2)) :
    a-y ≠ 0 ∧ (x-w)/(a-y) ≤ r := by
  have hs : 1/d ≤ 1-y/a := by linarith
  have hp : 0 < 1-y/a := lt_of_lt_of_le (by positivity) hs
  have h₀ : 0 < a-y := by
    have := (div_lt_iff₀ ha).mp (show y/a < 1 by linarith)
    linarith
  have he:(x-w)/(a-y) = x/a - ((w*a-x*y)/a^2)/(1-y/a) := by
    rw [show 1-y/a=(a-y)/a by field_simp]
    field_simp
    ring
  refine ⟨h₀.ne',?_⟩
  rw [he,sub_le_comm,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = (x/a-r)*(d*(1-y/a)) := by ring
    _ ≤ (x/a-r)*1 := mul_le_mul_of_nonpos_left ((div_le_iff₀' hd).mp hs) (sub_nonpos.mpr hx)
    _ ≤ _ := by linarith

theorem updateBound : claim_26 := by
  intro m p z j d hp hz hd hb i
  let u := z+Pi.single j d
  have hpos : 0 < valR p u := aboveSingle hz j hd.le
  have hj : barrier p j u ≤ 1-1/d :=
    (shiftInequalities m p z hp hz j j d hd.le).1.trans hb
  obtain ⟨h₁,h₂⟩ := shiftInequalities m p z hp hz i j d hd.le
  have hder := ((alongDerivative (pderiv i p) z j d).fun_div
    (alongDerivative p z j d) hpos.ne').deriv
  unfold barrier at h₁ h₂ hj ⊢
  rw [hder,pderiv_comm j i] at h₂
  have hnew := updateEstimate hpos hd hj h₁ h₂
  simp only [map_sub,valR,u] at hnew ⊢
  exact hnew

open Matrix Finset
open scoped ComplexOrder
variable {d:ℕ}

def PencilOf (p:Multi m) (A:Fin m → Mat d) : Prop :=
  ∀ w:Vec m, eval₂ ofRealHom w p = (∑ i, w i • A i).det

theorem splitCoefficients (P:MvPolynomial (Fin m) ℂ) :
    ∃ p q:Multi m, ∀ w:Vec m,
      eval w P = eval₂ ofRealHom w p +
        I*eval₂ ofRealHom w q := by
  induction P using induction_on with
  | C c =>
    refine ⟨C c.re,C c.im,?_⟩
    intro w
    simp [mul_comm I,re_add_im]
  | add P Q hp hq =>
    obtain ⟨p,q,hp⟩ := hp
    obtain ⟨r,s,hq⟩ := hq
    refine ⟨p+r,q+s,?_⟩
    intro w
    rw [map_add,hp,hq,eval₂_add,eval₂_add]
    ring
  | mul_X P i hp =>
    obtain ⟨p,q,hp⟩ := hp
    refine ⟨p*X i,q*X i,?_⟩
    intro w
    simp only [map_mul,hp,eval_X,eval₂_mul,eval₂_X]
    ring

theorem existsPencil (A:Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef) :
    ∃ p:Multi m, PencilOf p A := by
  let M:Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) ℂ) :=
    Matrix.of (fun a b => ∑ i, X i * C (A i a b))
  have he (w:Vec m) : eval w M.det = (∑ i, w i • A i).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext a b
    change eval w (M a b) = _
    simp [M,Matrix.sum_apply]
  obtain ⟨p,q,h⟩ := splitCoefficients M.det
  have hq : q=0 := by
    apply MvPolynomial.funext
    intro u
    let v:Vec m := fun i => u i
    have hh:(∑ i, v i • A i).IsHermitian := by
      rw [IsHermitian,conjTranspose_sum]
      exact sum_congr rfl fun i _ => ((ha i).isHermitian.smul
        (show IsSelfAdjoint (v i) by simp [v,IsSelfAdjoint])).eq
    have ht := Matrix.det_conjTranspose (∑ i, v i • A i)
    rw [hh.eq,← he,h,show v=(fun i => (u i:ℂ)) from rfl,evalReal35,evalReal35] at ht
    have hv := congrArg Complex.im ht
    simp [mul_im] at hv
    rw [map_zero]
    linarith
  refine ⟨p,?_⟩
  intro w
  rw [← he,h,hq,eval₂_zero,mul_zero,add_zero]

theorem positiveTraceScale (A:Fin m → Mat d) (hd : 0 < d)
    (hs:(∑ i, A i) = 1) {e:ℝ} (he : ∀ i, trace (A i) ≤ (e:ℂ)) :
    0 < e := by
  by_contra! h
  have hu : ∑ i, (trace (A i)).re ≤ 0 := by
    apply sum_nonpos
    intro i _
    exact (Complex.le_def.mp (he i)).1.trans h
  rw [← re_sum,← Matrix.trace_sum,hs,Matrix.trace_one,Fintype.card_fin,
    natCast_re] at hu
  exact (not_le.mpr (Nat.cast_pos.mpr hd)) hu

variable {A:Fin m → Mat d}

theorem PencilOf.stable (h:PencilOf p A) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∑ i, A i = 1) : realStable p := by
  intro w hw
  rw [h]
  apply neverZero18 (b:=1)
  intro v hv
  let a (i:Fin m) := (star v ⬝ᵥ (A i) *ᵥ v).re
  have hnon (i) : 0 ≤ a i := (Complex.nonneg_iff.mp ((ha i).dotProduct_mulVec_nonneg v)).1
  have hpos : 0 < ∑ i, a i := by
    unfold a
    rw [← re_sum,← dotProduct_sum,← Matrix.sum_mulVec,hs]
    exact (Complex.pos_iff.mp ((Matrix.PosDef.one:(1:Mat d).PosDef).dotProduct_mulVec_pos hv)).1
  obtain ⟨j,hj,hj'⟩ := (sum_pos_iff_of_nonneg (fun i _ => hnon i)).mp hpos
  rw [one_mul,Matrix.sum_mulVec,dotProduct_sum,im_sum]
  have he (i:Fin m) : (star v ⬝ᵥ (w i • A i) *ᵥ v).im = (w i).im * a i := by
    have hz := (Complex.nonneg_iff.mp ((ha i).dotProduct_mulVec_nonneg v)).2
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_im,← hz,mul_zero,zero_add]
  simp_rw [he]
  exact sum_pos' (fun i _ => mul_nonneg (hw i).le (hnon i)) ⟨j,hj,mul_pos (hw j) hj'⟩

theorem PencilOf.realValue (h:PencilOf p A) (u:RV m) :
    (valR p u:ℂ) = (∑ i, (u i:ℂ) • A i).det :=
  (evalReal35 p u).symm.trans (h _)

theorem PencilOf.above (h:PencilOf p A) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∑ i, A i = 1) {t:ℝ} (ht : 0 < t) : isAbove p (fun _ => t) := by
  intro u hu
  have hp (s:Finset (Fin m)) : (∑ i ∈ s, (u i:ℂ) • A i).PosSemidef := by
    induction s using Finset.induction with
    | empty => rw [sum_empty];exact PosSemidef.zero
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact ((ha i).smul (by simp [Complex.nonneg_iff,hu i])).add ih
  have hd:((t:ℂ) • (1:Mat d) + ∑ i, (u i:ℂ) • A i).PosDef :=
    (PosDef.one.smul (by simp [Complex.pos_iff,ht])).add_posSemidef (hp univ)
  have hv := hd.det_pos
  have he := h.realValue ((fun _ => t)+u)
  simp only [Pi.add_apply,ofReal_add,add_smul,sum_add_distrib,← Finset.smul_sum,hs] at he
  rw [← he] at hv
  exact (Complex.pos_iff.mp hv).1

theorem PencilOf.line (h:PencilOf p A) (w:Vec m) (j:Fin m) (s:ℂ) :
    eval₂ ofRealHom (w+Pi.single j s) p =
      ((∑ i, w i • A i)+s • A j).det := by
  rw [h]
  simp [Pi.add_apply,Pi.single_apply,add_smul,sum_add_distrib,ite_smul]

theorem scalarLinearTerm (t:ℂ) (B:Mat d) :
    linDet17 (t • (1:Mat d)) B = t^(d-1)*trace B := by
  rw [linDet17,sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [Matrix.trace,mul_sum]
  intro σ _ hσ
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro i _
  have hh : ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra! hv
    apply hσ
    apply Equiv.ext
    intro j
    change σ j = j
    by_cases hj : j=i
    · subst j
      by_contra hne
      exact hne (σ.injective (hv _ hne))
    exact hv _ hj
  obtain ⟨j,hj,hj'⟩ := hh
  apply mul_eq_zero_of_left
  exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (by simp [hj'])

theorem evalDirectional (p:Multi m) (w:Vec m) (j:Fin m) :
    HasDerivAt (fun s:ℂ => eval₂ ofRealHom (w+Pi.single j s) p)
      (eval₂ ofRealHom w (pderiv j p)) 0 := by
  have hv := ((linearSlice14 j w p).hasDerivAt (w j+(0:ℂ))).comp 0
    ((hasDerivAt_id' (0:ℂ)).const_add (w j))
  rw [sliceDeriv14,mul_one,sliceEval14,add_zero,Function.update_eq_self] at hv
  have he (s:ℂ) : Function.update w j (w j+s) = w+Pi.single j s := by
    funext i
    by_cases h : i=j <;> simp [h]
  simp only [Function.comp_def,sliceEval14,he] at hv
  exact hv

theorem PencilOf.initial (h:PencilOf p A) (hs : ∑ i, A i = 1) (hd : 0 < d)
    {t:ℝ} (ht : 0 < t) (i:Fin m) :
    (barrier p i (fun _ => t):ℂ) = trace (A i)/(t:ℂ) := by
  let u:RV m := fun _ => t
  have hx := evalDirectional p (fun _ => (t:ℂ)) i
  simp only [h.line,← Finset.smul_sum,hs] at hx
  have hj := hx.unique (detDeriv17 ((t:ℂ) • (1:Mat d)) (A i))
  rw [scalarLinearTerm] at hj
  have he := h.realValue u
  simp only [u,← Finset.smul_sum,hs,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at he
  change (barrier p i u:ℂ) = _
  rw [barrier,ofReal_div,valR,← evalReal35]
  change eval₂ ofRealHom (fun _ => (t:ℂ)) (pderiv i p) /
    (valR p (fun _ => t):ℂ) = _
  rw [he,hj,show (t:ℂ)^d = (t:ℂ)^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel hd]]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0))

noncomputable def evolve (p:Multi m) (L:List (Fin m)) : Multi m :=
  L.foldr (fun i q => q-pderiv i q) p

noncomputable def stepVector (δ:ℝ) (L:List (Fin m)) : RV m :=
  (L.map fun j => (Pi.single j δ:RV m)).sum

theorem allSteps (δ:ℝ) (m:ℕ) :
    stepVector δ (List.finRange m) = fun _ => δ := by
  rw [stepVector,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  funext i
  rw [Finset.sum_apply]
  exact (Finset.sum_pi_single i (fun _ => δ) univ).trans (ite_eq_left (Finset.mem_univ _))

theorem evolveEvaluation (h:PencilOf p A) (L:List (Fin m)) (w:Vec m) :
    eval₂ ofRealHom w (evolve p L) =
      (L.foldr varAct (fun y => (∑ i, y i • A i).det)) w := by
  induction L generalizing w with
  | nil => exact h w
  | cons i L ih =>
    have he:L.foldr varAct (fun y => (∑ j, y j • A j).det) =
        fun v => eval₂ ofRealHom v (evolve p L) :=
      funext fun v => (ih v).symm
    rw [List.foldr_cons,he,varAct,(evalDirectional (evolve p L) w i).deriv]
    change eval₂Hom ofRealHom w
      (evolve p L - pderiv i (evolve p L)) = _
    rw [map_sub]
    rfl

-- Pair each differential operator with one coordinate shift.
theorem evolveBounds (hp : realStable p) (hz : isAbove p z) {δ:ℝ} (hd : 0 < δ)
    (hb : ∀ i, barrier p i z ≤ 1-1/δ) (L:List (Fin m)) :
    realStable (evolve p L) ∧ isAbove (evolve p L) (z+stepVector δ L) ∧
      ∀ i, barrier (evolve p L) i (z+stepVector δ L) ≤ 1-1/δ := by
  induction L with
  | nil => simpa [evolve,stepVector] using And.intro hp (And.intro hz hb)
  | cons j L ih =>
    obtain ⟨hp',hz',hb'⟩ := ih
    have hv : barrier (evolve p L) j (z+stepVector δ L) < 1 :=
      (hb' j).trans_lt (sub_lt_self _ (by positivity))
    have ha := keepAbove _ _ _ _ hp' hz' hv
    have he : z+stepVector δ (j::L) = z+stepVector δ L+Pi.single j δ := by
      unfold stepVector
      rw [List.map_cons,List.sum_cons]
      abel
    rw [he]
    refine ⟨nextStable hp' j,aboveAdd ha ?_,?_⟩
    · intro i
      by_cases hi : i=j <;> simp [hi,hd.le]
    intro i
    exact (updateBound _ _ _ _ _ hp' hz' hd (hb' j) i).2.trans (hb' i)

theorem mixedPositive (h:PencilOf p A) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∑ i, A i = 1) {t δ:ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hb : ∀ i, barrier p i (fun _ => t) ≤ 1-1/δ)
    (r:ℝ) (hr : t+δ ≤ r) : mixed A r ≠ 0 := by
  let L := List.finRange m
  have hu := (evolveBounds (h.stable ha hs) (h.above ha hs ht) hδ hb L).2.1
  have hpos : 0 < valR (evolve p L) (fun _ => r) := by
    have hv := hu (fun _ => r-(t+δ)) (fun _ => sub_nonneg.mpr hr)
    have he:((fun _ => t)+stepVector δ L)+(fun _ => r-(t+δ)) = (fun _ => r) := by
      unfold L
      rw [allSteps]
      funext i
      simp only [Pi.add_apply]
      ring
    rwa [he] at hv
  rw [prove_claim_21 _ _ _ ha hs,← evolveEvaluation h,evalReal35]
  exact ofReal_ne_zero.mpr hpos.ne'

theorem mixedEstimate : claim_20 := by
  intro d m A ε hd ha hs he
  have hε := positiveTraceScale A hd hs he
  let t := ε+Real.sqrt ε
  let δ := 1+Real.sqrt ε
  have ht : 0 < t := by unfold t;positivity
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨p,hp⟩ := existsPencil A ha
  have hh := Real.sq_sqrt hε.le
  have hv:ε/t = 1-1/δ := by
    field_simp
    unfold t δ
    nlinarith
  have hb (i:Fin m) : barrier p i (fun _ => t) ≤ 1-1/δ := by
    have hu := congrArg Complex.re (hp.initial hs hd ht i)
    rw [ofReal_re,div_ofReal_re] at hu
    rw [hu,← hv]
    exact div_le_div_of_nonneg_right (Complex.le_def.mp (he i)).1 ht.le
  have htop : t+δ=(1+Real.sqrt ε)^2 := by unfold t δ;nlinarith
  have root : ∃ r, maxroot (mixed A) r := by
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨a,ha'⟩ := prove_claim_18 _ _ A ha
      exact ⟨_,atLast ha'⟩
  obtain ⟨r,hr⟩ := root
  exact ⟨r,hr,le_of_not_gt fun he' => mixedPositive hp ha hs ht hδ hb r
    (htop.trans_le he'.le) hr.1⟩

open Finset
open scoped ComplexOrder ComplexConjugate

variable {n k:ℕ} {a b:Fin (n+1) → ℝ} {u:Fin n → ℝ} {z:ℂ}

noncomputable def rotated (z:ℂ) (r:ℝ) := (z.im:ℂ) + ((r-z.re:ℝ):ℂ)*I
noncomputable def angleAt (z:ℂ) (r:ℝ) := (rotated z r).arg
noncomputable def totalAngle {d:ℕ} (a:Fin d → ℝ) (z:ℂ) := ∑ i, angleAt z (a i)

theorem rotatedReal (z:ℂ) (r:ℝ) : (rotated z r).re = z.im := by simp [rotated]
theorem rotatedImag (z:ℂ) (r:ℝ) : (rotated z r).im = r-z.re := by simp [rotated]

theorem phaseForm {d:ℕ} {a:Fin d → ℝ} {f:CR} (hf : factored f a) (hz : 0 < z.im) :
    ∃ m:ℝ, 0 < m ∧ f z = (m:ℂ)*Complex.I^d*exp (totalAngle a z*I) := by
  obtain ⟨_,c,hc,he⟩ := hf
  have hp (r:ℝ) : 0 < ‖rotated z r‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hh := rotatedReal z r
    rw [h,zero_re] at hh
    exact hz.ne hh
  refine ⟨c*∏ i, ‖rotated z (a i)‖,mul_pos hc (prod_pos fun _ _ => hp _),?_⟩
  have hv (r:ℝ) : z-r = (‖rotated z r‖:ℂ)*I*exp (angleAt z r*I) := by
    rw [mul_right_comm,angleAt,norm_mul_exp_arg_mul_I]
    apply Complex.ext <;> simp [mul_re,mul_im,rotatedReal,rotatedImag]
  rw [he,totalAngle,ofReal_sum,Finset.sum_mul,exp_sum,
    ofReal_mul,ofReal_prod]
  simp_rw [hv]
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

noncomputable def rayAngle (x r t:ℝ) :=
  arg ((t:ℂ) + (((1-t)*(r-x):ℝ):ℂ)*I)

noncomputable def raySum {d:ℕ} (a:Fin d → ℝ) (x t:ℝ) :=
  ∑ i, rayAngle x (a i) t

theorem rayContinuous (x r:ℝ) :
    ContinuousOn (rayAngle x r) (Set.Icc 0 1) := by
  by_cases he : r=x
  · subst r
    apply continuousOn_const (c:=(0:ℝ)) |>.congr
    intro t ht
    simp [rayAngle,arg_ofReal_of_nonneg ht.1]
  intro t ht
  let w (t:ℝ) := (t:ℂ) + (((1-t)*(r-x):ℝ):ℂ)*I
  have hm : w t ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases ht.1.eq_or_lt with h|h
    · right
      simp [w,← h,sub_ne_zero.mpr he]
    left
    simpa [w] using h
  have hw:Continuous w := by unfold w;fun_prop
  exact ((continuousAt_arg hm).comp hw.continuousAt).continuousWithinAt

theorem rayStartPos {x r:ℝ} (h : x < r) : rayAngle x r 0 = Real.pi/2 := by
  apply arg_eq_pi_div_two_iff.mpr
  simp [sub_pos.mpr h]

theorem rayStartNeg {x r:ℝ} (h : r < x) : rayAngle x r 0 = -(Real.pi/2) := by
  apply arg_eq_neg_pi_div_two_iff.mpr
  simp [sub_neg.mpr h]

theorem rayBounds (x r:ℝ) :
    -(Real.pi/2) ≤ rayAngle x r 0 ∧ rayAngle x r 0 ≤ Real.pi/2 := by
  rcases lt_trichotomy x r with h|h|h
  · rw [rayStartPos h];constructor <;> linarith [Real.pi_pos]
  · simp [rayAngle,h];positivity
  rw [rayStartNeg h];constructor <;> linarith [Real.pi_pos]

theorem rayFinish {d:ℕ} (a:Fin d → ℝ) (x:ℝ) : raySum a x 1 = 0 := by
  simp [raySum,rayAngle]

theorem angleOnRay {d:ℕ} (a:Fin d → ℝ) (x t:ℝ) (ht : t < 1) :
    raySum a x t = totalAngle a ((x:ℂ)+(t/(1-t):ℝ)*I) := by
  apply sum_congr rfl
  intro i _
  rw [rayAngle,angleAt,← arg_real_mul (rotated _ _) (sub_pos.mpr ht)]
  apply congrArg arg
  set y := t/(1-t) with hy
  apply Complex.ext <;> simp [mul_re,mul_im,rotatedReal,rotatedImag]
  rw [hy,mul_div_cancel₀ _ (sub_pos.mpr ht).ne']

theorem doubleGap (ha:Monotone a) (hb:Monotone b) (j:Fin n)
    {x:ℝ} (hl : b j.succ < x) (hr : x < a j.castSucc) :
    2*Real.pi ≤ raySum a x 0 - raySum b x 0 := by
  unfold raySum
  rw [← sum_sub_distrib]
  have hj : j.castSucc < j.succ := Nat.lt_succ_self _
  have hh (i:Fin (n+1)) : 0 ≤ rayAngle x (a i) 0 - rayAngle x (b i) 0 := by
    by_cases hi : i ≤ j.succ
    · rw [rayStartNeg ((hb hi).trans_lt hl)]
      exact sub_nonneg.mpr (rayBounds _ _).1
    rw [rayStartPos (hr.trans_le (ha (hj.trans (lt_of_not_ge hi)).le))]
    exact sub_nonneg.mpr (rayBounds _ _).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ {j.castSucc,j.succ})
    (fun i _ _ => hh i))
  rw [sum_pair hj.ne,rayStartPos hr,
    rayStartNeg ((hb hj.le).trans_lt hl),
    rayStartPos (hr.trans_le (ha hj.le)),rayStartNeg hl]
  linarith

-- A separated pair of root intervals forces opposite phases.
theorem oppositeAngle (ha:Monotone a) (hb:Monotone b) (j:Fin n)
    (h : b j.succ < a j.castSucc) :
    ∃ z:ℂ, 0 < z.im ∧ totalAngle a z-totalAngle b z=Real.pi := by
  obtain ⟨x,hl,hr⟩ := exists_between h
  let G (t:ℝ) := raySum a x t-raySum b x t
  have hg:ContinuousOn G (Set.Icc 0 1) :=
    (continuousOn_finsetSum _ (fun i _ => rayContinuous x (a i))).sub
      (continuousOn_finsetSum _ (fun i _ => rayContinuous x (b i)))
  have h₀:Real.pi < G 0 :=
    lt_of_lt_of_le (by linarith [Real.pi_pos]) (doubleGap ha hb j hl hr)
  have h₁:G 1 < Real.pi := by simp [G,rayFinish,Real.pi_pos]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hg
    (show Real.pi ∈ Set.Icc (G 1) (G 0) from ⟨h₁.le,h₀.le⟩)
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (fun e => h₀.ne (by rw [e,he]))
  have ht₁ : t < 1 := lt_of_le_of_ne ht.2 (fun e => h₁.ne (by rw [← e,he]))
  refine ⟨(x:ℂ)+(t/(1-t):ℝ)*I,?_,?_⟩
  · set y := t/(1-t)
    have hy : 0 < y := div_pos ht₀ (sub_pos.mpr ht₁)
    simpa
  rw [← angleOnRay _ _ _ ht₁,← angleOnRay _ _ _ ht₁]
  exact he

theorem cancellation {f g:CR} (hf : factored f a) (hg : factored g b)
    (hz : 0 < z.im) (hh : totalAngle a z-totalAngle b z=Real.pi) :
    ∃ u v:ℝ, 0 < u ∧ 0 < v ∧ u+v=1 ∧ (u:ℂ)*f z + (v:ℂ)*g z=0 := by
  obtain ⟨p,hp,he⟩ := phaseForm hf hz
  obtain ⟨q,hq,he'⟩ := phaseForm hg hz
  have ht : exp (totalAngle a z*I) =
      -exp (totalAngle b z*I) := by
    rw [sub_eq_iff_eq_add.mp hh,ofReal_add,add_mul,exp_add,
      exp_pi_mul_I,neg_one_mul]
  refine ⟨q/(p+q),p/(p+q),by positivity,by positivity,by field_simp;ring,?_⟩
  rw [he,he',ht,ofReal_div,ofReal_div]
  ring

def MixtureProperty (n:ℕ) (f:Fin k → CR) :=
  ∀ c:Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
    ∃ a:Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i:ℂ)*f i z) a

theorem upperNonzero {d:ℕ} {α:Fin d → ℝ} {f:CR} (hf : factored f α)
    (hz : 0 < z.im) : f z ≠ 0 := by
  obtain ⟨_,c,hc,he⟩ := hf
  rw [he]
  apply mul_ne_zero (by exact_mod_cast hc.ne')
  apply prod_ne_zero_iff.mpr
  intro i _
  exact sub_ne_zero.mpr (fun h => by rw [h,ofReal_im] at hz;exact lt_irrefl _ hz)

theorem singleMixture {f:Fin k → CR} (h:MixtureProperty n f) (j:Fin k) :
    ∃ a:Fin (n+1) → ℝ, factored (f j) a := by
  let c (i:Fin k) : ℝ := if j=i then 1 else 0
  have hs := h c (by intro i;unfold c;split <;> simp) (by simp [c])
  simpa [c,apply_ite ofReal,ite_mul] using hs

theorem mixturesOrdered {f:Fin k → CR} (h:MixtureProperty n f) {i j:Fin k}
    (hf : factored (f i) a) (hg : factored (f j) b) (r:Fin n) :
    a r.castSucc ≤ b r.succ := by
  by_contra! hgap
  obtain ⟨z,hz,ha⟩ := oppositeAngle hf.1 hg.1 r hgap
  obtain ⟨u,v,hu,hv,he,hw⟩ := cancellation hf hg hz ha
  let c (p:Fin k) := (if i=p then u else 0)+(if j=p then v else 0)
  have hc (p:Fin k) : 0 ≤ c p := by unfold c;split_ifs <;> linarith
  have ht : ∑ p, c p = 1 := by simp [c,sum_add_distrib,he]
  obtain ⟨l,hl⟩ := h _ hc ht
  apply upperNonzero hl hz
  simpa [c,apply_ite ofReal,add_mul,ite_mul,sum_add_distrib] using hw

theorem commonOfMixtures {f:Fin k → CR} (hk : 0 < k) (h:MixtureProperty n f) :
    common n f := by
  have:Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  choose a ha using singleMixture h
  let b (j:Fin n) := univ.sup' univ_nonempty (fun i => a i j.castSucc)
  refine ⟨b,?_,?_⟩
  · intro x y hxy
    apply sup'_le
    intro i hi
    exact ((ha i).1 (Fin.castSucc_le_castSucc_iff.mpr hxy)).trans
      (le_sup' (fun i => a i y.castSucc) hi)
  intro i
  refine ⟨_,ha i,?_⟩
  intro j
  exact ⟨le_sup' (fun i => a i j.castSucc) (mem_univ _),
    sup'_le _ _ (fun t _ => mixturesOrdered h (ha t) (ha i) j)⟩

theorem positiveMix {ι:Type} [Fintype ι] {w v:ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hv : ∀ i, 0 < v i) : 0 < ∑ i, w i*v i := by
  obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, w i ≠ 0 from hs ▸ one_ne_zero)
  exact sum_pos' (fun j _ => mul_nonneg (hw j) (hv j).le)
    ⟨_,hi,mul_pos (lt_of_le_of_ne (hw i) hi'.symm) (hv i)⟩

theorem positiveScale {d:ℕ} {f:CR} {a:Fin d → ℝ} (h : factored f a)
    (c:ℝ) (hc : 0 < c) : factored (fun z => (c:ℂ)*f z) a := by
  obtain ⟨ha,r,hr,he⟩ := h
  refine ⟨ha,c*r,mul_pos hc hr,fun z => ?_⟩
  dsimp only
  rw [he,ofReal_mul,mul_assoc]

open Matrix
variable {d m:ℕ} {l:Fin m → ℕ}

theorem outerAveragePSD {r:ℕ} (v:Fin r → Vec d) (p:Fin r → ℝ)
    (h : ∀ j, 0 ≤ p j) : (∑ j, (p j:ℂ) • outerM (v j)).PosSemidef := by
  have hs (S:Finset (Fin r)) : (∑ j ∈ S, (p j:ℂ) • outerM (v j)).PosSemidef := by
    induction S using Finset.induction with
    | empty => rw [sum_empty];exact PosSemidef.zero
    | @insert j S hj ih =>
      rw [sum_insert hj]
      exact ((posSemidef_vecMulVec_self_star _).smul
        (show (0:ℂ) ≤ p j by simp [Complex.nonneg_iff,h j])).add ih
  exact hs univ

theorem weightedLeafSum (v:(i:Fin m) → Fin (l i) → Vec d)
    (p:(i:Fin m) → Fin (l i) → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, 0 < ∑ j, p i j) :
    ∃ a:Fin d → ℝ, factored (fun z => ∑ t:ChoiceAt l, leaf v p t z) a := by
  let w (i) := ∑ j, p i j
  let P (i) (j:Fin (l i)) := p i j / w i
  have hP (i) : ∑ j, P i j = 1 := by
    unfold P w
    rw [← sum_div,div_self (hs i).ne']
  let A (i) := ∑ j, (P i j:ℂ) • outerM (v i j)
  have ha (i) : (A i).PosSemidef :=
    outerAveragePSD _ _ (fun j => div_nonneg (hp i j) (hs i).le)
  obtain ⟨a,h⟩ := prove_claim_18 d m A ha
  have he:(fun z => ∑ t:ChoiceAt l, leaf v p t z) =
      fun z => (((∏ i, w i):ℝ):ℂ)*mixed A z := by
    funext z
    have hu:(∑ t:ChoiceAt l, leaf v P t z) = mixed A z :=
      iter16 l v P hP (z • (1:Mat d))
    rw [← hu,mul_sum,ofReal_prod]
    apply sum_congr rfl
    intro t _
    rw [leaf,leaf,← mul_assoc,← prod_mul_distrib]
    refine congrArg₂ (·*·) (prod_congr rfl ?_) rfl
    intro i _
    rw [← ofReal_mul,show w i * P i (t i) = p i (t i) from mul_div_cancel₀ _ (hs i).ne']
  rw [he]
  exact ⟨a,positiveScale h _ (prod_pos fun i _ => hs i)⟩

theorem singleLeaf (v:(i:Fin m) → Fin (l i) → Vec d)
    (p:(i:Fin m) → Fin (l i) → ℝ) (hp : weights p) (s:ChoiceAt l) :
    ∃ a:Fin d → ℝ, factored (leaf v p s) a := by
  let b (i) (j:Fin (l i)) := if j=s i then p i j else 0
  have hb (i) (j:Fin (l i)) : 0 ≤ b i j := by unfold b;split;exact (hp.1 _ _).le;exact le_rfl
  have hsum (i) : 0 < ∑ j, b i j := by simpa [b] using hp.1 i (s i)
  have he:(fun z => ∑ t:ChoiceAt l, leaf v b t z) = leaf v p s := by
    funext z
    rw [sum_eq_single_of_mem s (mem_univ _)]
    · simp [leaf,b]
    intro t _ hn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    rw [leaf,prod_eq_zero (mem_univ j) (by simp [b,hj]),zero_mul]
  rw [← he]
  exact weightedLeafSum v b hb hsum

noncomputable def conditionWeights (p:(i:Fin m) → Fin (l i) → ℝ)
    (s:ChoiceAt l) (i:Fin m) (c:Fin (l i) → ℝ) (k:Fin m) (j:Fin (l k)) :=
  if k < i then (if j=s k then p k j else 0)
  else if h : k=i then p k j * c (Fin.cast (congrArg l h) j) else p k j

theorem conditionalSum (v:(i:Fin m) → Fin (l i) → Vec d)
    (p:(i:Fin m) → Fin (l i) → ℝ) (s:ChoiceAt l)
    (i:Fin m) (c:Fin (l i) → ℝ) (z:ℂ) :
    (∑ j:Fin (l i), (c j:ℂ) * ∑ t:ChoiceAt l,
      if (∀ k:Fin m, k < i → t k=s k) ∧ t i=j then leaf v p t z else 0) =
      ∑ t:ChoiceAt l, leaf v (conditionWeights p s i c) t z := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases ht : ∀ k, k < i → t k=s k
  · have he (k:Fin m) : conditionWeights p s i c k (t k) =
        p k (t k)*(if k=i then c (t i) else 1) := by
      rcases lt_trichotomy k i with hk|hk|hk
      · simp [conditionWeights,hk,hk.ne,ht _ hk]
      · subst k;simp [conditionWeights]
      simp [conditionWeights,hk.ne',not_lt.mpr hk.le]
    rw [sum_eq_single_of_mem (t i) (mem_univ _)]
    · rw [ite_eq_left ⟨ht,rfl⟩,leaf,leaf]
      simp only [he,ofReal_mul,apply_ite ofReal,ofReal_one,prod_mul_distrib,
        prod_ite_eq',Finset.mem_univ,ite_true]
      ring
    intro b _ hne
    rw [ite_eq_right (fun h => hne h.2.symm),mul_zero]
  push Not at ht
  obtain ⟨k,hk,ht⟩ := ht
  have hb : ¬ ∀ j, j < i → t j=s j := fun h => ht (h k hk)
  have he : conditionWeights p s i c k (t k) = 0 := by simp [conditionWeights,hk,ht]
  simp only [hb,false_and,ite_false,mul_zero,sum_const_zero]
  rw [leaf,prod_eq_zero (mem_univ k) (by simp [he]),zero_mul]

theorem interlaceVector (v:(i:Fin m) → Fin (l i) → Vec (n+1))
    (p:(i:Fin m) → Fin (l i) → ℝ) (hp : weights p) : family n l (leaf v p) := by
  refine ⟨singleLeaf v p hp,?_⟩
  intro s i
  apply commonOfMixtures (Nat.zero_lt_of_lt (s i).isLt)
  intro c hc hs
  have hn (k:Fin m) (j:Fin (l k)) : 0 ≤ conditionWeights p s i c k j := by
    unfold conditionWeights
    split_ifs <;> first | exact le_rfl | exact (hp.1 _ _).le | exact mul_nonneg (hp.1 _ _).le (hc _)
  have hh (k:Fin m) : 0 < ∑ j, conditionWeights p s i c k j := by
    rcases lt_trichotomy k i with hk|hk|hk
    · simpa [conditionWeights,hk] using hp.1 k (s k)
    · subst k
      simpa [conditionWeights,mul_comm] using positiveMix hc hs (hp.1 i)
    simp [conditionWeights,hk.ne',not_lt.mpr hk.le,hp.2]
  simp_rw [conditionalSum]
  exact weightedLeafSum v _ hn hh

open scoped Matrix.Norms.L2Operator MatrixOrder

theorem normRoot {d:ℕ} (hd : 0 < d) {T:Mat d} (h : 0 ≤ T) : charF T ‖T‖ = 0 := by
  have:Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have he := Matrix.mem_spectrum_iff_isRoot_charpoly.mp
    (spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg T h))
  have ht (z:ℂ) : scalar (Fin d) z = z • (1:Mat d) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.scalar_apply,h]
  rw [Polynomial.IsRoot.def,Matrix.eval_charpoly,ht] at he
  exact he

theorem chooseSmall (hd : 0 < d) (hl : ∀ i, 0 < l i)
    (v:(i:Fin m) → Fin (l i) → Vec d)
    (p:(i:Fin m) → Fin (l i) → ℝ) (hp : weights p)
    {ε:ℝ} (hu:(∑ i, ∑ j, (p i j:ℂ) • outerM (v i j)) = 1)
    (ht : ∀ i, trace (∑ j, (p i j:ℂ) • outerM (v i j)) ≤ (ε:ℂ)) :
    ∃ s:ChoiceAt l, ‖∑ i, outerM (v i (s i))‖ ≤ (1+Real.sqrt ε)^2 := by
  cases d with
  | zero => omega
  | succ d =>
    let A i := ∑ j, (p i j:ℂ) • outerM (v i j)
    have ha (i) : (A i).PosSemidef := outerAveragePSD _ _ (fun j => (hp.1 i j).le)
    obtain ⟨r,hr,hr'⟩ := mixedEstimate _ _ A ε hd ha hu ht
    obtain ⟨s,x,y,hx,hy,hxy⟩ := prove_claim_11 _ _ _ _ hl (interlaceVector v p hp)
    have he := hy.1
    dsimp only at he
    rw [prove_claim_16 _ _ l v p hp] at he
    have hn : 0 ≤ ∑ i, outerM (v i (s i)) :=
      sum_nonneg fun i _ => (posSemidef_vecMulVec_self_star _).nonneg
    refine ⟨s,(hx.2 _ ?_).trans (hxy.trans ((hr.2 y he).trans hr'))⟩
    rw [leaf,normRoot hd hn,mul_zero]

variable {r:ℕ}

noncomputable def place (u:Vec d) (j:Fin r) : Vec (d*r) := fun i =>
  let p := finProdFinEquiv.symm i
  if p.2=j then (Real.sqrt r:ℂ)*u p.1 else 0

noncomputable def averageBlock (r:ℕ) (u:Vec d) :=
  ∑ j:Fin r, (((r:ℝ)⁻¹:ℝ):ℂ) • outerM (place u j)

theorem placedEntry (u:Vec d) (i l:Fin d) (a b j:Fin r) :
    outerM (place u j) (finProdFinEquiv (i,a)) (finProdFinEquiv (l,b)) =
      if a=j ∧ b=j then (r:ℂ)*outerM u i l else 0 := by
  simp only [outerM,vecMulVec_apply,Pi.star_apply,place,Equiv.symm_apply_apply]
  by_cases ha : a=j <;> by_cases hb : b=j <;> simp [ha,hb]
  have he:(Real.sqrt r:ℂ)^2 = r := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg r)
  linear_combination u i * conj (u l) * he

theorem averageEntry (hr : 0 < r) (u:Vec d) (i l:Fin d) (a b:Fin r) :
    averageBlock r u (finProdFinEquiv (i,a)) (finProdFinEquiv (l,b)) =
      if a=b then outerM u i l else 0 := by
  rw [averageBlock,Matrix.sum_apply,sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Matrix.smul_apply,placedEntry]
    have hn:(r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_cases h : a=b <;> simp [h,Ne.symm,hn]
  intro j _ hj
  rw [Matrix.smul_apply,placedEntry,ite_eq_right (fun h => hj h.1.symm),smul_zero]

theorem averageIdentity (hr : 0 < r) (u:Fin m → Vec d) (hu : ∑ i, outerM (u i) = 1) :
    ∑ i, averageBlock r (u i) = 1 := by
  ext x y
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨l,b⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [Matrix.sum_apply]
  simp_rw [averageEntry hr]
  by_cases h : a=b
  · subst b
    simp only [ite_true,← Matrix.sum_apply,hu,Matrix.one_apply,
      Equiv.apply_eq_iff_eq,Prod.mk.injEq,and_true]
  simp [h]

theorem averageTrace (hr : 0 < r) (u:Vec d) :
    trace (averageBlock r u) = (((r:ℝ)*∑ i, normSq (u i):ℝ):ℂ) := by
  rw [Matrix.trace,← Equiv.sum_comp (finProdFinEquiv (m:=d) (n:=r)),Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,averageEntry hr,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,outerM,vecMulVec_apply,Pi.star_apply,
    star_def,mul_conj,ofReal_mul,ofReal_natCast,ofReal_sum]

theorem compressNorm {T:Mat n} (h : 0 ≤ T) (f:Fin d → Fin n)
    (hf:Function.Injective f) : ‖T.submatrix f f‖ ≤ ‖T‖ := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _)
    (h.posSemidef.submatrix f).nonneg).mpr
  have hu := (Matrix.le_iff.mp (IsSelfAdjoint.le_algebraMap_norm_self T
    (IsSelfAdjoint.of_nonneg h))).submatrix f
  rw [Matrix.le_iff]
  simp only [submatrix_sub,Pi.sub_apply,Algebra.algebraMap_eq_smul_one,
    submatrix_smul,Pi.smul_apply,submatrix_one _ hf] at hu ⊢
  exact hu

theorem partitionNorm (r:ℕ) (δ:ℝ) (u:Fin m → Vec d) (hd : 0 < d)
    (hr : 0 < r) (hu : ∑ i, outerM (u i) = 1) (ht : ∀ i, (∑ j, normSq (u i j)) ≤ δ) :
    ∃ s:Fin m → Fin r, ∀ j:Fin r, ‖∑ i with s i=j, outerM (u i)‖ ≤
      (1/Real.sqrt r+Real.sqrt δ)^2 := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  let v (i:Fin m) (j:Fin r) := place (u i) j
  let p (_:Fin m) (_:Fin r) := (r:ℝ)⁻¹
  have hp : weights (l:=fun _:Fin m => r) p := by
    refine ⟨fun _ _ => inv_pos.mpr hr',?_⟩
    intro i
    simp [p,hr'.ne']
  have he (i:Fin m) : trace (averageBlock r (u i)) ≤ (((r:ℝ)*δ:ℝ):ℂ) := by
    rw [averageTrace hr,Complex.le_def]
    simp [mul_le_mul_of_nonneg_left (ht i) hr'.le]
  obtain ⟨s,hs⟩ := chooseSmall (Nat.mul_pos hd hr) (l:=fun _:Fin m => r)
    (fun _ => hr) v p hp (averageIdentity hr u hu) he
  refine ⟨s,?_⟩
  intro j
  let f (i:Fin d) := finProdFinEquiv (i,j)
  let T := ∑ i, outerM (v i (s i))
  have hT : 0 ≤ T := sum_nonneg fun i _ => (posSemidef_vecMulVec_self_star _).nonneg
  have hsub:T.submatrix f f = (r:ℂ) • ∑ i with s i=j, outerM (u i) := by
    ext a b
    simp only [T,f,v,submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,placedEntry,
      and_self,Finset.sum_filter,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by by_cases e : s i=j <;> simp [e,Ne.symm]
  have hf:Function.Injective f := fun _ _ e => congrArg Prod.fst (finProdFinEquiv.injective e)
  have hh := (compressNorm hT f hf).trans hs
  rw [hsub,norm_smul,norm_natCast,Real.sqrt_mul hr'.le] at hh
  apply le_of_mul_le_mul_left _ hr'
  apply hh.trans_eq
  have hq := Real.sq_sqrt hr'.le
  have hv : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr'
  field_simp
  rw [hq]

def cols (A:Mat n) (i:Fin n) : Vec n := fun k => A k i
def mask (s:Finset (Fin n)) := diagonal (fun i => if i ∈ s then (1:ℂ) else 0)

theorem sumCols (A:Mat n) (s:Finset (Fin n)) :
    ∑ i ∈ s, outerM (cols A i) = A*mask s*Aᴴ := by
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  simp only [mask,mul_diagonal,conjTranspose_apply,outerM,cols,vecMulVec_apply,Pi.star_apply]
  simp [mul_ite,ite_mul]

theorem maskFacts (s:Finset (Fin n)) :
    (mask s)ᴴ=mask s ∧ mask s*mask s=mask s ∧ mask s ≤ 1 := by
  have he:(mask s)ᴴ=mask s := by simp [mask,diagonal_conjTranspose]
  have hh : mask s*mask s=mask s := by
    rw [mask,diagonal_mul_diagonal]
    simp
  have hp : 0 ≤ mask s := by
    rw [mask,nonneg_iff_posSemidef]
    exact PosSemidef.diagonal fun i => by simp;split <;> norm_num
  have ht := l2_opNorm_conjTranspose_mul_self (mask s)
  rw [he,hh] at ht
  exact ⟨he,hh,(CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp (by nlinarith)⟩

theorem maskNorm {A:Mat n} {s:Finset (Fin n)} (u:Fin m → Vec n)
    (f:Fin n → Fin m) (hi:Function.Injective f) (he : ∀ i, u (f i)=cols A i)
    (c:Fin m → Fin r) (j:Fin r) (hs : ∀ i ∈ s, c (f i)=j) :
    ‖mask s*(Aᴴ*A)*mask s‖ ≤ ‖∑ i with c i=j,outerM (u i)‖ := by
  have hb : s.image f ⊆ Finset.univ.filter (fun i => c i=j) := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨Finset.mem_univ _,hs i h⟩
  have ht := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sum_le_sum_of_subset_of_nonneg (f:=fun i => outerM (u i)) hb
      (fun _ _ _ => (posSemidef_vecMulVec_self_star _).nonneg))
    (sum_nonneg fun _ _ => (posSemidef_vecMulVec_self_star _).nonneg)
  rw [sum_image hi.injOn] at ht
  simp_rw [he,sumCols] at ht
  have hh : ‖(A*mask s)ᴴ*(A*mask s)‖ = ‖(A*mask s)*(A*mask s)ᴴ‖ :=
    CStarRing.norm_star_mul_self.trans CStarRing.norm_self_mul_star.symm
  obtain ⟨h₁,h₂,_⟩ := maskFacts s
  rw [conjTranspose_mul,h₁,Matrix.mul_assoc A,← Matrix.mul_assoc (mask s) (mask s),h₂] at hh
  simp only [Matrix.mul_assoc] at hh ht ⊢
  exact hh.trans_le ht

-- Take square roots of (1+T)/2 and (1-T)/2. Together their
-- columns form a tight frame with squared lengths 1/2.
theorem halfRoot {T:Mat n} (h:T.IsHermitian) (hn : ‖T‖ ≤ 1)
    (hz : ∀ i, T i i=0) :
    ∃ A:Mat n, Aᴴ*A=(1/2:ℝ) • (1+T) ∧ (∑ i,outerM (cols A i))=(1/2:ℝ) • (1+T) ∧
      ∀ i, (∑ j,normSq (cols A i j)) ≤ 1/2 := by
  have ht := IsSelfAdjoint.le_algebraMap_norm_self (-T) h.neg.isSelfAdjoint
  rw [norm_neg,Algebra.algebraMap_eq_smul_one] at ht
  have hu : -T ≤ 1 := ht.trans ((smul_le_smul_of_nonneg_right hn zero_le_one).trans_eq (one_smul _ _))
  have hv : 0 ≤ (1/2:ℝ) • (1+T) :=
    smul_nonneg (by norm_num) (by rw [← neg_le_iff_add_nonneg'];exact neg_le.mp hu)
  let A := CFC.sqrt ((1/2:ℝ) • (1+T))
  have ha:Aᴴ=A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have he:A*A=(1/2:ℝ) • (1+T) := CFC.sqrt_mul_sqrt_self _ hv
  have hf:Aᴴ*A=(1/2:ℝ) • (1+T) := by rwa [ha]
  refine ⟨A,hf,?_,?_⟩
  · rw [sumCols,ha]
    simpa [mask] using he
  intro i
  have hx := congrArg (fun B => B i i) hf
  have hc:((∑ j, normSq (cols A i j):ℝ):ℂ) = 1/2 := by
    simp only [ofReal_sum,cols,← mul_conj]
    simpa [Matrix.mul_apply,hz,real_smul,mul_comm] using hx
  exact le_of_eq (ofReal_injective (by rw [hc];norm_num))

theorem halfOrder {A T:Mat n} {s:Finset (Fin n)} {e:ℝ} (he : 0 < e)
    (ha:Aᴴ*A=(1/2:ℝ) • (1+T)) (hb : ‖mask s*(Aᴴ*A)*mask s‖ ≤ (1+e)/2) :
    mask s*T*mask s ≤ e • (1:Mat n) := by
  obtain ⟨hh,hm,hl⟩ := maskFacts s
  have hp : 0 ≤ mask s*(Aᴴ*A)*mask s := by
    have hw := (Matrix.posSemidef_conjTranspose_mul_self A).conjTranspose_mul_mul_same (mask s)
    rw [hh] at hw
    exact hw.nonneg
  have hu := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) hp).mp hb
  rw [Algebra.algebraMap_eq_smul_one] at hu
  have ht := (Matrix.le_iff.mp hu).conjTranspose_mul_mul_same (mask s)
  rw [hh,mul_sub,sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,hm,
    ← Matrix.mul_assoc (mask s) (mask s*(Aᴴ*A)),← Matrix.mul_assoc (mask s) (mask s),
    hm,Matrix.mul_assoc _ (mask s) (mask s),hm] at ht
  have hx := Matrix.le_iff.mpr ht
  rw [ha,mul_smul_comm,smul_mul_assoc,mul_add,Matrix.mul_one,add_mul,hm] at hx
  have hv := smul_le_smul_of_nonneg_left hx (show (0:ℝ) ≤ 2 by norm_num)
  rw [smul_smul,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,
    show (2:ℝ)*((1+e)/2)=1+e by ring,add_smul,one_smul] at hv
  exact (le_of_add_le_add_left hv).trans (smul_le_smul_of_nonneg_left hl he.le)

variable {T:Mat n} {b:ℝ}

theorem normFromBounds (h:T.IsHermitian) (hb : 0 ≤ b)
    (hu:T ≤ b • (1:Mat n)) (hl : -T ≤ b • (1:Mat n)) : ‖T‖ ≤ b := by
  cases subsingleton_or_nontrivial (Mat n) with
  | inl hs => simpa only [Subsingleton.elim T 0,norm_zero] using hb
  | inr ht =>
    rw [← Algebra.algebraMap_eq_smul_one] at hu hl
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum T h.isSelfAdjoint with he|he
    · exact (le_algebraMap_iff_spectrum_le h.isSelfAdjoint).mp hu _ he
    have hh : algebraMap ℝ (Mat n) (-b) ≤ T := by rw [map_neg];exact neg_le.mp hl
    exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum h.isSelfAdjoint).mp hh _ he)

-- Refine the two sets of colors to control both signs of T.
theorem paveContraction {ε:ℝ} (he : 0 < ε) (hr : 0 < r)
    (hr' : (1/Real.sqrt r+Real.sqrt (1/2))^2 ≤ (1+ε)/2)
    (hn : 0 < n) (ht:T.IsHermitian) (hu : ‖T‖ ≤ 1)
    (hz : ∀ i,T i i=0) :
    ∃ c:Fin n → Fin (r*r), ∀ j, let D := mask (Finset.univ.filter fun i => c i=j);
      ‖D*T*D‖ ≤ ε := by
  obtain ⟨A,ha,ha',ha''⟩ := halfRoot ht hu hz
  obtain ⟨B,hb,hb',hb''⟩ := halfRoot ht.neg (by rwa [norm_neg]) (by simp [hz])
  let v := Fin.append (cols A) (cols B)
  have h1 : ∑ i,outerM (v i) = 1 := by
    rw [Fin.sum_univ_add]
    simp only [v,Fin.append_left,Fin.append_right,ha',hb',← smul_add]
    rw [show (1+T)+(1+ -T)=(2:ℝ) • (1:Mat n) by rw [two_smul];abel,smul_smul]
    norm_num
  have h2 (i) : (∑ j,normSq (v i j)) ≤ 1/2 := by
    refine Fin.addCases ?_ ?_ i
    · intro k;simpa only [v,Fin.append_left] using ha'' k
    intro k;simpa only [v,Fin.append_right] using hb'' k
  obtain ⟨s,hs⟩ := partitionNorm r (1/2) v hn hr h1 h2
  let c (i:Fin n) := finProdFinEquiv (s (Fin.castAdd n i),s (Fin.natAdd n i))
  refine ⟨c,?_⟩
  intro j D
  let J := Finset.univ.filter fun i => c i=j
  obtain ⟨⟨u,w⟩,heq⟩ := finProdFinEquiv.surjective j
  have hj (i:Fin n) (h : i ∈ J) :
      (s (Fin.castAdd n i),s (Fin.natAdd n i))=(u,w) :=
    finProdFinEquiv.injective ((mem_filter.mp h).2.trans heq.symm)
  have hh:Dᴴ=D := (maskFacts J).1
  refine normFromBounds ?_ he.le ?_ ?_
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,ht.eq,hh,Matrix.mul_assoc]
  · exact halfOrder (s:=J) he ha ((maskNorm (s:=J) (A:=A) v (Fin.castAdd n) (Fin.castAdd_injective n n) (Fin.append_left (cols A) (cols B)) s u
      (fun i h => congrArg Prod.fst (hj i h))).trans ((hs _).trans hr'))
  rw [← neg_mul,← mul_neg]
  exact halfOrder (s:=J) he hb ((maskNorm (s:=J) (A:=B) v (Fin.natAdd n) (Fin.natAdd_injective n n) (Fin.append_right (cols A) (cols B)) s w
    (fun i h => congrArg Prod.snd (hj i h))).trans ((hs _).trans hr'))

theorem actingNorm (T:Mat n) (x:EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) T x‖ = Real.sqrt (∑ i, normSq ((T.mulVec x.ofLp) i)) := by
  rw [EuclideanSpace.norm_eq]
  simp only [normSq_eq_norm_sq]
  rfl

theorem opEquivalence (T:Mat n) (hb : 0 ≤ b) : opBound T b ↔ ‖T‖ ≤ b := by
  rw [Matrix.cstar_norm_def]
  constructor
  · intro ho
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hb
    intro x hx
    rw [actingNorm]
    apply ho
    simp only [normSq_eq_norm_sq,← EuclideanSpace.norm_sq_eq,hx,one_pow]
  intro ht x hx
  let y:EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hy : ‖y‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖x i‖^2) = 1
    simp only [← normSq_eq_norm_sq,hx,Real.sqrt_one]
  have he := (toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) T).le_opNorm y
  rw [actingNorm,hy,mul_one] at he
  exact he.trans ht

theorem prove_claim_9 : Audit.A2568.claim_9 := by
  intro e he
  let t := Real.sqrt ((1+e)/2)-Real.sqrt (1/2)
  have ht : 0 < t := sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by linarith))
  obtain ⟨r,hr⟩ := exists_nat_gt ((1/t)^2)
  have hr' : 0 < (r:ℝ) := lt_trans (by positivity) hr
  have hq:(1/Real.sqrt r+Real.sqrt (1/2))^2 ≤ (1+e)/2 := by
    have hh := Real.sqrt_lt_sqrt (by positivity) hr
    rw [Real.sqrt_sq (by positivity),div_lt_iff₀ ht] at hh
    have hv := (div_lt_iff₀' (Real.sqrt_pos.mpr hr')).mpr hh
    exact (Real.le_sqrt (by positivity) (by positivity)).mp (by unfold t at hv;linarith)
  refine ⟨r*r,?_⟩
  intro n T h hz
  cases n with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    intro j b hb ht x hx
    simp at hx
  | succ n =>
    let U := ‖T‖⁻¹ • T
    have hU:U.IsHermitian := h.smul (by simp [IsSelfAdjoint])
    have hu : ‖U‖ ≤ 1 := by
      unfold U
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      rcases eq_or_ne ‖T‖ 0 with h₀|h₀
      · simp [h₀]
      exact (inv_mul_cancel₀ h₀).le
    have hd (i) : U i i=0 := by unfold U;rw [Matrix.smul_apply,hz,smul_zero]
    have hv : ‖T‖ • U = T := by
      by_cases h₀:T=0
      · simp [h₀]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀) _
    obtain ⟨c,hc⟩ := paveContraction he (Nat.cast_pos.mp hr') hq (by omega) hU hu hd
    refine ⟨c,?_⟩
    intro j b hb hop
    have hn := (opEquivalence _ hb).mp hop
    let D := mask (Finset.univ.filter fun i => c i=j)
    have heq:(of fun i k => if c i=j ∧ c k=j then T i k else 0) = D*T*D := by
      ext i k
      unfold D mask
      rw [of_apply,mul_diagonal,diagonal_mul]
      by_cases hi : c i=j <;> by_cases hk : c k=j <;> simp [hi,hk]
    rw [heq]
    apply (opEquivalence _ (mul_nonneg he.le hb)).mpr
    conv_lhs => rw [← hv,mul_smul_comm,smul_mul_assoc,norm_smul,Real.norm_of_nonneg (norm_nonneg T)]
    rw [mul_comm e]
    exact mul_le_mul hn (hc j) (norm_nonneg _) hb

end Sub.S8340
