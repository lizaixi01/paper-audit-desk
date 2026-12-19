import Mathlib
import Audit.A2568

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8328

open Audit.A2568

open Filter Set Metric
open scoped Topology ComplexConjugate

variable {g : ℂ → ℂ} {x : ℝ} {w : ℂ}

-- The maximum principle for the real part, obtained by exponentiating.
theorem realPartBound (ha : ∀ w : ℂ, ‖w‖ ≤ 1 → AnalyticAt ℂ g w)
    (hb : ∀ w : ℂ, ‖w‖ = 1 → (g w).re ≤ 0) : (g 0).re ≤ 0 := by
  have h : DifferentiableOn ℂ (Complex.exp ∘ g) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact (ha z hz).cexp.differentiableAt.differentiableWithinAt
  have hl (z : ℂ) (hz : z ∈ frontier (ball (0:ℂ) 1)) : ‖(Complex.exp ∘ g) z‖ ≤ 1 := by
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hz
    rw [Function.comp_apply,Complex.norm_exp,Real.exp_le_one_iff]
    exact hb z hz
  have hs := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.diffContOnCl_ball (Subset.refl _)) hl (subset_closure (mem_ball_self zero_lt_one))
  rwa [Function.comp_apply,Complex.norm_exp,Real.exp_le_one_iff] at hs

theorem diskDenom (hx : |x| < 1) (hw : ‖w‖ ≤ 1) : 1-(x:ℂ)*w ≠ 0 := by
  have ht : ‖(x:ℂ)*w‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg x) hw).trans_lt hx
  exact sub_ne_zero.mpr fun e => ht.ne (by rw [← e,norm_one])

-- Its value at zero is the secant slope from x to zero. On the
-- circle its real part equals twice Im g(w) Im w divided by |w-x|².
noncomputable def slopeKernel (g : ℂ → ℂ) (x : ℝ) (w : ℂ) :=
  dslope g (x:ℂ) w - (g w-g x)*w/(1-(x:ℂ)*w)

theorem kernelAnalytic (ha : ∀ w : ℂ, ‖w‖ ≤ 1 → AnalyticAt ℂ g w)
    (hx : |x| < 1) (hw : ‖w‖ ≤ 1) : AnalyticAt ℂ (slopeKernel g x) w := by
  have hg := ha w hw
  exact (hg.dslope _).sub (((hg.sub analyticAt_const).mul analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (diskDenom hx hw))

theorem kernelBoundary (hx : |x| < 1) (hr : (g x).im=0) (hw : ‖w‖ = 1) :
    (slopeKernel g x w).re * Complex.normSq (w-x) = 2 * ((g w).im*w.im) := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw];norm_num)
  have hs : w ≠ (x:ℂ) := by
    intro he
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hw
    exact hx.ne hw
  have hp : 0 < Complex.normSq (w-x) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hs)
  have hh : 1-(x:ℂ)*w = conj (w-x)*w := by
    rw [map_sub,Complex.conj_ofReal,sub_mul,mul_comm (conj w),Complex.mul_conj,
      ← Complex.sq_norm,hw]
    norm_num
  rw [slopeKernel,dslope_of_ne g hs,slope_def_field,hh,mul_div_mul_right _ _ hn,
    Complex.sub_re,Complex.div_re,Complex.div_re,Complex.normSq_conj,Complex.conj_re,
    Complex.conj_im,Complex.sub_im,hr,Complex.sub_im,Complex.ofReal_im]
  field_simp
  ring

theorem diskInequality (ha : ∀ w : ℂ, ‖w‖ ≤ 1 → AnalyticAt ℂ g w)
    (hs : ∀ w : ℂ, ‖w‖ = 1 → (g w).im*w.im ≤ 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h₀ : (g 0).im=0) (hx : (g (-(t:ℂ))).im=0) :
    (g 0).re ≤ (g (-(t:ℂ))).re ∧
    (1+t)^2*((g 0).re-(g (-(t:ℂ))).re) ≤ t * (deriv g 0).re := by
  have hv : |-t| < 1 := by rwa [abs_neg,abs_of_pos ht]
  have hz : |(0:ℝ)| < 1 := by norm_num
  have hp (w : ℂ) (hw : ‖w‖ = 1) : (slopeKernel g (-t) w).re ≤ 0 := by
    have hb := kernelBoundary (g:=g) hv (by simpa using hx) hw
    have hn : w - ((-t:ℝ):ℂ) ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,Complex.norm_real,Real.norm_eq_abs] at hw
      exact hv.ne hw
    exact le_of_mul_le_mul_right (by rw [zero_mul,hb];linarith [hs _ hw])
      (Complex.normSq_pos.mpr hn)
  have h₁ := realPartBound (g:=slopeKernel g (-t)) (fun _ => kernelAnalytic ha hv) hp
  let G (w : ℂ) := (((1+t)^2:ℝ):ℂ)*slopeKernel g (-t) w - slopeKernel g 0 w
  have hg (w : ℂ) : (G w).re =
      (1+t)^2*(slopeKernel g (-t) w).re - (slopeKernel g 0 w).re := by
    simp only [G,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h₂ : (G 0).re ≤ 0 := by
    apply realPartBound
    · intro w hw
      exact (analyticAt_const.mul (kernelAnalytic ha hv hw)).sub (kernelAnalytic ha hz hw)
    intro w hw
    have hleft := kernelBoundary (g:=g) hv (by simpa using hx) hw
    have hright := kernelBoundary (g:=g) hz (by simpa using h₀) hw
    simp only [Complex.ofReal_zero,sub_zero,← Complex.sq_norm,hw,one_pow,mul_one] at hright
    have hnorm : Complex.normSq (w-((-t:ℝ):ℂ)) ≤ (1+t)^2 := by
      rw [← Complex.sq_norm]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [hw,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ht] using
        norm_sub_le w ((-t:ℝ):ℂ)
    rw [hg,sub_nonpos]
    exact (mul_le_mul_of_nonpos_right hnorm (hp w hw)).trans_eq
      ((mul_comm _ _).trans (hleft.trans hright.symm))
  have hkernel : (slopeKernel g (-t) 0).re =
      ((g 0).re-(g (-(t:ℂ))).re)/t := by
    have hh : (0:ℂ) ≠ -(t:ℂ) := by simp [ht.ne']
    rw [slopeKernel,Complex.ofReal_neg,dslope_of_ne _ hh,slope_def_field,
      zero_sub,neg_neg,mul_zero,zero_div,sub_zero,Complex.div_ofReal_re,Complex.sub_re]
  rw [hkernel] at h₁
  rw [hg,hkernel,show slopeKernel g 0 0 = deriv g 0 by simp [slopeKernel,dslope_same],sub_nonpos] at h₂
  rw [← mul_div_assoc,div_le_iff₀ ht,mul_comm (deriv g 0).re] at h₂
  rw [div_le_iff₀ ht,zero_mul,sub_nonpos] at h₁
  exact ⟨h₁,h₂⟩

-- The square of the Cayley map sends the open disk to the slit
-- plane and preserves the sign of the imaginary part.
noncomputable def diskPoint (d t : ℝ) (w : ℂ) :=
  (d:ℂ) * ((1+(t:ℂ)*w)/(1-(t:ℂ)*w))^2

theorem diskPointMaps {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ht' : t < 1)
    (hw : ‖w‖ ≤ 1) :
    (∃ b : ℝ, 0 < b ∧ (diskPoint d t w).im = b*w.im) ∧
    ((diskPoint d t w).im = 0 → 0 ≤ (diskPoint d t w).re) := by
  let u := (t:ℂ)*w
  let v := (1+u)/(1-u)
  have hu : ‖u‖ < 1 := by
    rw [show u=(t:ℂ)*w from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le hw).trans_lt ht'
  have hne : 1-u ≠ 0 := sub_ne_zero.mpr fun h => hu.ne (by rw [← h,norm_one])
  have hp := Complex.normSq_pos.mpr hne
  have hv : 0 < v.re := by
    have hh : Complex.normSq u < 1 := by rw [← Complex.sq_norm];nlinarith [norm_nonneg u]
    rw [Complex.normSq_apply] at hh
    unfold v
    rw [Complex.div_re,← add_div]
    apply div_pos _ hp
    simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    nlinarith
  have hi : v.im = (2*t/Complex.normSq (1-u))*w.im := by
    have he : u.im = t*w.im := by simp [u,Complex.mul_im]
    unfold v
    rw [Complex.div_im,Complex.add_re,Complex.add_im,Complex.sub_im,Complex.sub_re,
      Complex.one_re,Complex.one_im,he]
    ring
  change (∃ b : ℝ, 0 < b ∧ ((d:ℂ)*v^2).im = _) ∧
    (((d:ℂ)*v^2).im = 0 → 0 ≤ ((d:ℂ)*v^2).re)
  simp only [sq,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,sub_zero]
  constructor
  · exact ⟨d*2*v.re*(2*t/Complex.normSq (1-u)),by positivity,by rw [hi];ring⟩
  intro h
  have hh : v.im=0 := by
    have he : (d*2*v.re)*v.im=0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  rw [hh]
  nlinarith [mul_pos hd (mul_pos hv hv)]

theorem diskPointZero (d t : ℝ) : diskPoint d t 0 = (d:ℂ) := by simp [diskPoint]

theorem diskPointAt (d t : ℝ) :
    diskPoint d t (-t) = ((d * ((1-t^2)/(1+t^2))^2 : ℝ):ℂ) := by
  simp only [diskPoint,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add,mul_neg,sub_neg_eq_add,
    ← sub_eq_add_neg,sq]

theorem diskPointAnalytic (d : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) (hw : ‖w‖ ≤ 1) :
    AnalyticAt ℂ (diskPoint d t) w := by
  have hp : AnalyticAt ℂ (fun z => (t:ℂ)*z) w := analyticAt_const.mul analyticAt_id
  have hden := diskDenom (x:=t) (by rwa [abs_of_pos ht]) hw
  exact analyticAt_const.mul (((analyticAt_const.add hp).div (analyticAt_const.sub hp) hden).pow 2)

theorem diskPointDerivative (d t : ℝ) :
    HasDerivAt (diskPoint d t) (((4*d*t:ℝ):ℂ)) 0 := by
  have hh := (hasDerivAt_id' (0:ℂ)).const_mul (t:ℂ)
  have hv := (((hh.const_add 1).div (hh.const_sub 1) (by simp)).pow 2).const_mul (d:ℂ)
  convert hv using 1
  · rfl
  push_cast
  simp only [Pi.div_apply,mul_zero,add_zero,sub_zero,div_one,one_pow]
  ring

-- Apply the disk estimate at -t, then let t approach one. This
-- simultaneously yields monotonicity and the tangent inequality.
theorem slitInequalities {f : ℂ → ℂ} (ha : ∀ z : ℂ, (z.im=0 → 0 ≤ z.re) → AnalyticAt ℂ f z)
    (hr : ∀ r : ℝ, 0 ≤ r → (f r).im=0)
    (hs : ∀ z : ℂ, (f z).im*z.im ≤ 0) {d : ℝ} (hd : 0 < d) :
    (f d).re ≤ (f 0).re ∧ (f d).re ≤ (f 0).re+d*(deriv f d).re := by
  let x (t : ℝ) := d*((1-t^2)/(1+t^2))^2
  let y (t : ℝ) := (f (x t)).re
  have hx (t) : 0 ≤ x t := by unfold x;positivity
  have hcont : Continuous x := by
    unfold x
    fun_prop (disch:=intro;positivity)
  have hy : Continuous y := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hv := (ha (x t) (by simp [hx])).continuousAt
    have ht : ContinuousAt (f ∘ Complex.ofReal) (x t) := hv.comp Complex.continuous_ofReal.continuousAt
    have hh : ContinuousAt ((f ∘ Complex.ofReal) ∘ x) t := ht.comp hcont.continuousAt
    exact Complex.continuous_re.continuousAt.comp hh
  have hf : HasDerivAt f (deriv f d) (d:ℂ) :=
    (ha _ (by simp [hd.le])).differentiableAt.hasDerivAt
  have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (f d).re ≤ y t ∧
      (1+t)^2*((f d).re-y t) ≤ t*((deriv f d).re*(4*d*t)) := by
    let G := f ∘ diskPoint d t
    have hg (z : ℂ) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ G z :=
      (ha _ (diskPointMaps hd ht.1 ht.2 hz).2).comp (diskPointAnalytic _ ht.1 ht.2 hz)
    have him (z : ℂ) (hz : ‖z‖=1) : (G z).im*z.im ≤ 0 := by
      obtain ⟨b,hb,he⟩ := (diskPointMaps hd ht.1 ht.2 hz.le).1
      have hw := hs (diskPoint d t z)
      rw [he,mul_left_comm] at hw
      exact nonpos_of_mul_nonpos_right hw hb
    have h₀ : G 0 = f d := by unfold G;rw [Function.comp_apply,diskPointZero]
    have hx' : G (-(t:ℂ)) = f (x t) := by unfold G;rw [Function.comp_apply,diskPointAt]
    have ht' : deriv G 0 = deriv f d * (((4*d*t:ℝ):ℂ)) := by
      have hv : HasDerivAt f (deriv f d) (diskPoint d t 0) := by rw [diskPointZero];exact hf
      exact (hv.comp 0 (diskPointDerivative d t)).deriv
    have hu := diskInequality hg him ht.1 ht.2 (by rw [h₀];exact hr d hd.le)
      (by rw [hx'];exact hr _ (hx _))
    rw [h₀,hx',ht',Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hu
    exact hu
  have hclosed : IsClosed {t : ℝ | (f d).re ≤ y t ∧
      (1+t)^2*((f d).re-y t) ≤ t*((deriv f d).re*(4*d*t))} :=
    (isClosed_le (continuous_const (y:=(f d).re)) hy).inter
      (isClosed_le (show Continuous (fun t : ℝ => (1+t)^2*((f d).re-y t)) by fun_prop)
        (show Continuous (fun t : ℝ => t*((deriv f d).re*(4*d*t))) by fun_prop))
  have ht := closure_minimal (s:=Ioo (0:ℝ) 1) (fun t ht => hh t ht) hclosed
    (show (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) by rw [closure_Ioo zero_ne_one];simp)
  rw [Set.mem_ofPred_eq] at ht
  have hv : y 1 = (f 0).re := by simp [y,x]
  rw [hv] at ht
  exact ⟨ht.1,by linarith [ht.2]⟩

variable {m : ℕ} {p : Multi m} {z : RV m} {i j : Fin m}

-- A logarithmic derivative in the open poly-half-plane has
-- nonpositive imaginary part, by the univariate root expansion.
theorem strictOrZero (hp : realStable p) {u : Vec m} (hu : upper u) (i : Fin m) :
    let L := MvPolynomial.eval₂ Complex.ofRealHom u (MvPolynomial.pderiv i p) /
      MvPolynomial.eval₂ Complex.ofRealHom u p
    L = 0 ∨ L.im < 0 := by
  let P := linearSlice14 i u p
  have he (q : Multi m) : (linearSlice14 i u q).eval (u i) =
      MvPolynomial.eval₂ Complex.ofRealHom u q := by simp [sliceEval14]
  have hn : P.eval (u i) ≠ 0 := by unfold P;rw [he];exact hp _ hu
  have hv : P ≠ 0 := fun h => hn (by simp [h])
  have hr (r : ℂ) (hr : r ∈ P.roots) : r.im < (u i).im := by
    have hh : P.eval r = 0 := (Polynomial.mem_roots hv).mp hr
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

theorem upperSign (hp : realStable p) {u : Vec m} (hu : upper u) (i : Fin m) :
    (MvPolynomial.eval₂ Complex.ofRealHom u (MvPolynomial.pderiv i p) /
      MvPolynomial.eval₂ Complex.ofRealHom u p).im ≤ 0 := by
  rcases strictOrZero hp hu i with h|h
  · rw [h,Complex.zero_im]
  exact h.le

theorem nextStable (hp : realStable p) (i : Fin m) :
    realStable (p-MvPolynomial.pderiv i p) := by
  intro u hu he
  change MvPolynomial.eval₂Hom Complex.ofRealHom u (p-MvPolynomial.pderiv i p) = 0 at he
  rw [map_sub] at he
  have hv : MvPolynomial.eval₂ Complex.ofRealHom u (MvPolynomial.pderiv i p) =
      MvPolynomial.eval₂ Complex.ofRealHom u p := (sub_eq_zero.mp he).symm
  have hs := strictOrZero hp hu i
  dsimp only at hs
  rw [hv,div_self (hp _ hu)] at hs
  simp at hs

noncomputable def along (p : Multi m) (z : RV m) (j : Fin m) (w : ℂ) :=
  (linearSlice14 j (fun k => z k) p).eval ((z j:ℂ)+w)

noncomputable def profile (p : Multi m) (z : RV m) (i j : Fin m) (w : ℂ) :=
  along (MvPolynomial.pderiv i p) z j w / along p z j w

theorem alongConj (p : Multi m) (z : RV m) (j : Fin m) (w : ℂ) :
    along p z j (conj w) = conj (along p z j w) := by
  rw [along,along,← sliceConj35,map_add,Complex.conj_ofReal]

theorem profileConj (p : Multi m) (z : RV m) (i j : Fin m) (w : ℂ) :
    profile p z i j (conj w) = conj (profile p z i j w) := by
  rw [profile,profile,alongConj,alongConj,map_div₀]

theorem realAlong (p : Multi m) (z : RV m) (j : Fin m) (t : ℝ) :
    along p z j t = (valR p (z+Pi.single j t):ℂ) := by
  have he : Function.update z j (z j+t) = z+Pi.single j t := by
    funext k
    by_cases h : k=j <;> simp [h]
  rw [along,← Complex.ofReal_add,sliceReal35,he]

theorem realProfile (p : Multi m) (z : RV m) (i j : Fin m) (t : ℝ) :
    profile p z i j t = (barrier p i (z+Pi.single j t):ℂ) := by
  rw [profile,realAlong,realAlong,barrier,Complex.ofReal_div]

theorem abovePositive (hz : isAbove p z) : 0 < valR p z := by simpa using hz 0 (by simp)

theorem aboveSingle (hz : isAbove p z) (j : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    0 < valR p (z+Pi.single j t) := by
  apply hz
  intro i
  by_cases h : i=j <;> simp [h,ht]

theorem nonzeroAbove (hp : realStable p) (hz : isAbove p z) (j : Fin m)
    (w : ℂ) (hw : w.im=0 → 0 ≤ w.re) : along p z j w ≠ 0 := by
  have hn (u : ℂ) (hu : 0 < u.im) : along p z j u ≠ 0 :=
    sliceUpper35 j p z hp (abovePositive hz).ne' _ (by simpa)
  rcases lt_trichotomy w.im 0 with h|h|h
  · intro h₀
    apply hn (conj w) (by simpa)
    rw [alongConj,h₀,map_zero]
  · have he : w = (w.re:ℂ) := Complex.ext rfl (by simpa)
    rw [he,realAlong]
    exact_mod_cast (aboveSingle hz j (hw h)).ne'
  exact hn w h

-- Approach the real coordinates from the upper half-plane. The
-- denominator on the limiting slice does not vanish there.
theorem upperAlong (hp : realStable p) (hz : isAbove p z) (i j : Fin m)
    (w : ℂ) (hw : 0 < w.im) : (profile p z i j w).im ≤ 0 := by
  let v (t : ℝ) := Function.update (fun k => (z k:ℂ)+t*Complex.I) j ((z j:ℂ)+w)
  let F (q : Multi m) (t : ℝ) := MvPolynomial.eval₂ Complex.ofRealHom (v t) q
  have hf (q : Multi m) : F q 0 = along q z j w := by
    unfold F v
    simp [along,sliceEval14]
  have hc (q : Multi m) : Continuous (F q) := by
    apply continuousEval35
    intro k
    by_cases h : k=j <;> simp [v,h] <;> fun_prop
  have hn : F p 0 ≠ 0 := by rw [hf];exact nonzeroAbove hp hz j w (by intro;linarith)
  have ht := ((hc (MvPolynomial.pderiv i p)).continuousAt.div (hc p).continuousAt hn)
  have hi : Tendsto (fun t => (F (MvPolynomial.pderiv i p) t/F p t).im) (𝓝[>] (0:ℝ))
      (𝓝 (profile p z i j w).im) := by
    rw [profile,← hf,← hf]
    exact (Complex.continuous_im.continuousAt.comp ht).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hi
  filter_upwards [self_mem_nhdsWithin] with t ht'
  apply upperSign hp _ i
  intro k
  have ht : 0 < t := ht'
  by_cases h : k=j <;> simp [v,h,hw,ht]

theorem signAlong (hp : realStable p) (hz : isAbove p z) (i j : Fin m)
    (w : ℂ) : (profile p z i j w).im*w.im ≤ 0 := by
  rcases lt_trichotomy w.im 0 with h|h|h
  · have he := upperAlong hp hz i j (conj w) (by simpa)
    rw [profileConj,Complex.conj_im,neg_nonpos] at he
    exact mul_nonpos_of_nonneg_of_nonpos he h.le
  · rw [h,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (upperAlong hp hz i j w h) h.le

theorem analyticProfile (hp : realStable p) (hz : isAbove p z) (i j : Fin m)
    (w : ℂ) (hw : w.im=0 → 0 ≤ w.re) : AnalyticAt ℂ (profile p z i j) w := by
  have ha (q : Multi m) : AnalyticAt ℂ (along q z j) w := by
    unfold along
    have hd : Differentiable ℂ (fun v : ℂ =>
        (linearSlice14 j (fun k => (z k:ℂ)) q).eval ((z j:ℂ)+v)) := by fun_prop
    exact hd.analyticAt w
  exact (ha _).div (ha _) (nonzeroAbove hp hz j w hw)

theorem prove_claim_24 : Audit.A2568.claim_24 := by
  intro m p z hp hz i j d hd
  rcases hd.eq_or_lt with he|he
  · subst d
    simp
  have ht : ∀ r : ℝ, 0 ≤ r → (profile p z i j r).im=0 :=
    fun r _ => by rw [realProfile,Complex.ofReal_im]
  have hl := slitInequalities (analyticProfile hp hz i j) ht (signAlong hp hz i j) he
  have hc := (analyticProfile hp hz i j (d:ℂ) (by simp [hd])).differentiableAt.hasDerivAt
  have hr := hc.real_of_complex
  simp_rw [realProfile,Complex.ofReal_re] at hr
  rw [← hr.deriv,show profile p z i j 0 = (barrier p i z:ℂ) by simpa using realProfile p z i j 0,
    realProfile,Complex.ofReal_re,Complex.ofReal_re] at hl
  exact hl

theorem aboveAdd (hz : isAbove p z) {u : RV m} (hu : ∀ i, 0 ≤ u i) :
    isAbove p (z+u) := by
  intro t ht
  rw [add_assoc]
  exact hz _ (fun i => add_nonneg (hu i) (ht i))

theorem barrierDecreases (hp : realStable p) (hz : isAbove p z)
    {u : RV m} (hu : ∀ i, 0 ≤ u i) (i : Fin m) :
    barrier p i (z+u) ≤ barrier p i z := by
  let S (s : Finset (Fin m)) : RV m := ∑ j ∈ s, Pi.single j (u j)
  have hs (s : Finset (Fin m)) (k : Fin m) : S s k = if k ∈ s then u k else 0 := by
    unfold S
    rw [Finset.sum_apply,Finset.sum_pi_single]
  have ht (s : Finset (Fin m)) : barrier p i (z+S s) ≤ barrier p i z := by
    induction s using Finset.induction with
    | empty => simp [S]
    | @insert j s hj ih =>
      have hh : ∀ k, 0 ≤ S s k := fun k => by rw [hs];split;exact hu _;exact le_rfl
      have he : z+S (insert j s) = z+S s+Pi.single j (u j) := by
        unfold S
        rw [Finset.sum_insert hj]
        abel
      rw [he]
      exact (prove_claim_24 _ _ _ hp (aboveAdd hz hh) i j _ (hu j)).1.trans ih
  have he : S Finset.univ = u := by funext k;rw [hs,ite_eq_left (Finset.mem_univ _)]
  simpa only [he] using ht Finset.univ

theorem prove_claim_25 : Audit.A2568.claim_25 := by
  intro m p z i hp hz hi t ht
  have hv := (barrierDecreases hp hz ht i).trans_lt hi
  rw [barrier,div_lt_iff₀ (hz _ ht),one_mul] at hv
  rw [valR,map_sub]
  exact sub_pos.mpr hv

theorem alongDerivative (p : Multi m) (z : RV m) (j : Fin m) (d : ℝ) :
    HasDerivAt (fun t : ℝ => valR p (z+Pi.single j t))
      (valR (MvPolynomial.pderiv j p) (z+Pi.single j d)) d := by
  let q := linearSlice14 j (fun k => (z k:ℂ)) p
  have hh := (q.hasDerivAt ((z j:ℂ)+d)).comp (d:ℂ)
    ((hasDerivAt_id' (d:ℂ)).const_add (z j:ℂ))
  have hc : HasDerivAt (along p z j) (along (MvPolynomial.pderiv j p) z j (d:ℂ)) (d:ℂ) := by
    unfold q at hh
    rw [sliceDeriv14,mul_one] at hh
    exact hh
  have ht := hc.real_of_complex
  simp_rw [realAlong,Complex.ofReal_re] at ht
  exact ht

theorem updateEstimate {a x y w r d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hy : y/a ≤ 1-1/d) (hx : x/a ≤ r) (ht : x/a ≤ r+d*((w*a-x*y)/a^2)) :
    a-y ≠ 0 ∧ (x-w)/(a-y) ≤ r := by
  have hs : 1/d ≤ 1-y/a := by linarith
  have hp : 0 < 1-y/a := lt_of_lt_of_le (by positivity) hs
  have h₀ : 0 < a-y := by
    have := (div_lt_iff₀ ha).mp (show y/a < 1 by linarith)
    linarith
  have he : (x-w)/(a-y) = x/a - ((w*a-x*y)/a^2)/(1-y/a) := by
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

theorem prove_claim_26 : Audit.A2568.claim_26 := by
  intro m p z j d hp hz hd hb i
  let u := z+Pi.single j d
  have hpos : 0 < valR p u := aboveSingle hz j hd.le
  have hj : barrier p j u ≤ 1-1/d :=
    (prove_claim_24 m p z hp hz j j d hd.le).1.trans hb
  obtain ⟨h₁,h₂⟩ := prove_claim_24 m p z hp hz i j d hd.le
  have hder := ((alongDerivative (MvPolynomial.pderiv i p) z j d).fun_div
    (alongDerivative p z j d) hpos.ne').deriv
  unfold barrier at h₁ h₂ hj ⊢
  rw [hder,MvPolynomial.pderiv_comm j i] at h₂
  have hnew := updateEstimate hpos hd hj h₁ h₂
  simp only [map_sub,valR,u] at hnew ⊢
  exact hnew

open Matrix Finset
open scoped ComplexOrder
variable {d : ℕ}

def PencilOf (p : Multi m) (A : Fin m → Mat d) : Prop :=
  ∀ w : Vec m, MvPolynomial.eval₂ Complex.ofRealHom w p = (∑ i, w i • A i).det

-- Build the determinant polynomial over the complex numbers, then
-- descend its coefficients by testing its imaginary part on real inputs.
theorem splitCoefficients (P : MvPolynomial (Fin m) ℂ) :
    ∃ p q : Multi m, ∀ w : Vec m,
      MvPolynomial.eval w P = MvPolynomial.eval₂ Complex.ofRealHom w p +
        Complex.I*MvPolynomial.eval₂ Complex.ofRealHom w q := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨MvPolynomial.C c.re,MvPolynomial.C c.im,?_⟩
    intro w
    simp [mul_comm Complex.I,Complex.re_add_im]
  | add P Q hp hq =>
    obtain ⟨p,q,hp⟩ := hp
    obtain ⟨r,s,hq⟩ := hq
    refine ⟨p+r,q+s,?_⟩
    intro w
    rw [map_add,hp,hq,MvPolynomial.eval₂_add,MvPolynomial.eval₂_add]
    ring
  | mul_X P i hp =>
    obtain ⟨p,q,hp⟩ := hp
    refine ⟨p*MvPolynomial.X i,q*MvPolynomial.X i,?_⟩
    intro w
    simp only [map_mul,hp,MvPolynomial.eval_X,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    ring

theorem existsPencil (A : Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef) :
    ∃ p : Multi m, PencilOf p A := by
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) ℂ) :=
    Matrix.of (fun a b => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i a b))
  have he (w : Vec m) : MvPolynomial.eval w M.det = (∑ i, w i • A i).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext a b
    change MvPolynomial.eval w (M a b) = _
    simp [M,Matrix.sum_apply]
  obtain ⟨p,q,h⟩ := splitCoefficients M.det
  have hq : q=0 := by
    apply MvPolynomial.funext
    intro u
    let v : Vec m := fun i => u i
    have hh : (∑ i, v i • A i).IsHermitian := by
      rw [IsHermitian,conjTranspose_sum]
      exact sum_congr rfl fun i _ => ((ha i).isHermitian.smul
        (show IsSelfAdjoint (v i) by simp [v,IsSelfAdjoint])).eq
    have ht := Matrix.det_conjTranspose (∑ i, v i • A i)
    rw [hh.eq,← he,h,show v=(fun i => (u i:ℂ)) from rfl,evalReal35,evalReal35] at ht
    have hv := congrArg Complex.im ht
    simp [Complex.mul_im] at hv
    rw [map_zero]
    linarith
  refine ⟨p,?_⟩
  intro w
  rw [← he,h,hq,MvPolynomial.eval₂_zero,mul_zero,add_zero]

theorem positiveTraceScale (A : Fin m → Mat d) (hd : 0 < d)
    (hs : (∑ i, A i) = 1) {e : ℝ} (he : ∀ i, trace (A i) ≤ (e:ℂ)) :
    0 < e := by
  by_contra! h
  have hu : ∑ i, (trace (A i)).re ≤ 0 := by
    apply sum_nonpos
    intro i _
    exact (Complex.le_def.mp (he i)).1.trans h
  rw [← Complex.re_sum,← Matrix.trace_sum,hs,Matrix.trace_one,Fintype.card_fin,
    Complex.natCast_re] at hu
  exact (not_le.mpr (Nat.cast_pos.mpr hd)) hu

variable {A : Fin m → Mat d}

theorem PencilOf.stable (h : PencilOf p A) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∑ i, A i = 1) : realStable p := by
  intro w hw
  rw [h]
  apply neverZero18 (b:=1)
  intro v hv
  let a (i : Fin m) := (star v ⬝ᵥ (A i) *ᵥ v).re
  have hnon (i) : 0 ≤ a i := (Complex.nonneg_iff.mp ((ha i).dotProduct_mulVec_nonneg v)).1
  have hpos : 0 < ∑ i, a i := by
    unfold a
    rw [← Complex.re_sum,← dotProduct_sum,← Matrix.sum_mulVec,hs]
    exact (Complex.pos_iff.mp ((Matrix.PosDef.one : (1:Mat d).PosDef).dotProduct_mulVec_pos hv)).1
  obtain ⟨j,hj,hj'⟩ := (sum_pos_iff_of_nonneg (fun i _ => hnon i)).mp hpos
  rw [one_mul,Matrix.sum_mulVec,dotProduct_sum,Complex.im_sum]
  have he (i : Fin m) : (star v ⬝ᵥ (w i • A i) *ᵥ v).im = (w i).im * a i := by
    have hz := (Complex.nonneg_iff.mp ((ha i).dotProduct_mulVec_nonneg v)).2
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.mul_im,← hz,mul_zero,zero_add]
  simp_rw [he]
  exact sum_pos' (fun i _ => mul_nonneg (hw i).le (hnon i)) ⟨j,hj,mul_pos (hw j) hj'⟩

theorem PencilOf.realValue (h : PencilOf p A) (u : RV m) :
    (valR p u:ℂ) = (∑ i, (u i:ℂ) • A i).det :=
  (evalReal35 p u).symm.trans (h _)

theorem PencilOf.above (h : PencilOf p A) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∑ i, A i = 1) {t : ℝ} (ht : 0 < t) : isAbove p (fun _ => t) := by
  intro u hu
  have hp (s : Finset (Fin m)) : (∑ i ∈ s, (u i:ℂ) • A i).PosSemidef := by
    induction s using Finset.induction with
    | empty => rw [sum_empty];exact PosSemidef.zero
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact ((ha i).smul (by simp [Complex.nonneg_iff,hu i])).add ih
  have hd : ((t:ℂ) • (1:Mat d) + ∑ i, (u i:ℂ) • A i).PosDef :=
    (PosDef.one.smul (by simp [Complex.pos_iff,ht])).add_posSemidef (hp univ)
  have hv := hd.det_pos
  have he := h.realValue ((fun _ => t)+u)
  simp only [Pi.add_apply,Complex.ofReal_add,add_smul,sum_add_distrib,← Finset.smul_sum,hs] at he
  rw [← he] at hv
  exact (Complex.pos_iff.mp hv).1

theorem PencilOf.line (h : PencilOf p A) (w : Vec m) (j : Fin m) (s : ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (w+Pi.single j s) p =
      ((∑ i, w i • A i)+s • A j).det := by
  rw [h]
  simp [Pi.add_apply,Pi.single_apply,add_smul,sum_add_distrib,ite_smul]

-- At a scalar matrix the linear determinant term simplifies:
-- a nonidentity permutation moves at least two indices, and at
-- least one off-diagonal factor survives after omitting one index.
theorem scalarLinearTerm (t : ℂ) (B : Mat d) :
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

theorem evalDirectional (p : Multi m) (w : Vec m) (j : Fin m) :
    HasDerivAt (fun s : ℂ => MvPolynomial.eval₂ Complex.ofRealHom (w+Pi.single j s) p)
      (MvPolynomial.eval₂ Complex.ofRealHom w (MvPolynomial.pderiv j p)) 0 := by
  have hv := ((linearSlice14 j w p).hasDerivAt (w j+(0:ℂ))).comp 0
    ((hasDerivAt_id' (0:ℂ)).const_add (w j))
  rw [sliceDeriv14,mul_one,sliceEval14,add_zero,Function.update_eq_self] at hv
  have he (s : ℂ) : Function.update w j (w j+s) = w+Pi.single j s := by
    funext i
    by_cases h : i=j <;> simp [h]
  simp only [Function.comp_def,sliceEval14,he] at hv
  exact hv

theorem PencilOf.initial (h : PencilOf p A) (hs : ∑ i, A i = 1) (hd : 0 < d)
    {t : ℝ} (ht : 0 < t) (i : Fin m) :
    (barrier p i (fun _ => t):ℂ) = trace (A i)/(t:ℂ) := by
  let u : RV m := fun _ => t
  have hx := evalDirectional p (fun _ => (t:ℂ)) i
  simp only [h.line,← Finset.smul_sum,hs] at hx
  have hj := hx.unique (detDeriv17 ((t:ℂ) • (1:Mat d)) (A i))
  rw [scalarLinearTerm] at hj
  have he := h.realValue u
  simp only [u,← Finset.smul_sum,hs,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at he
  change (barrier p i u:ℂ) = _
  rw [barrier,Complex.ofReal_div,valR,← evalReal35]
  change MvPolynomial.eval₂ Complex.ofRealHom (fun _ => (t:ℂ)) (MvPolynomial.pderiv i p) /
    (valR p (fun _ => t):ℂ) = _
  rw [he,hj,show (t:ℂ)^d = (t:ℂ)^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel hd]]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0))

noncomputable def evolve (p : Multi m) (L : List (Fin m)) : Multi m :=
  L.foldr (fun i q => q-MvPolynomial.pderiv i q) p

noncomputable def stepVector (δ : ℝ) (L : List (Fin m)) : RV m :=
  (L.map fun j => (Pi.single j δ : RV m)).sum

theorem allSteps (δ : ℝ) (m : ℕ) :
    stepVector δ (List.finRange m) = fun _ => δ := by
  rw [stepVector,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  funext i
  rw [Finset.sum_apply]
  exact (Finset.sum_pi_single i (fun _ => δ) univ).trans (ite_eq_left (Finset.mem_univ _))

theorem evolveEvaluation (h : PencilOf p A) (L : List (Fin m)) (w : Vec m) :
    MvPolynomial.eval₂ Complex.ofRealHom w (evolve p L) =
      (L.foldr varAct (fun y => (∑ i, y i • A i).det)) w := by
  induction L generalizing w with
  | nil => exact h w
  | cons i L ih =>
    have he : L.foldr varAct (fun y => (∑ j, y j • A j).det) =
        fun v => MvPolynomial.eval₂ Complex.ofRealHom v (evolve p L) :=
      funext fun v => (ih v).symm
    rw [List.foldr_cons,he,varAct,(evalDirectional (evolve p L) w i).deriv]
    change MvPolynomial.eval₂Hom Complex.ofRealHom w
      (evolve p L - MvPolynomial.pderiv i (evolve p L)) = _
    rw [map_sub]
    rfl

-- Preserve all coordinate barriers as each operator is applied.
theorem evolveBounds (hp : realStable p) (hz : isAbove p z) {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ i, barrier p i z ≤ 1-1/δ) (L : List (Fin m)) :
    realStable (evolve p L) ∧ isAbove (evolve p L) (z+stepVector δ L) ∧
      ∀ i, barrier (evolve p L) i (z+stepVector δ L) ≤ 1-1/δ := by
  induction L with
  | nil => simpa [evolve,stepVector] using And.intro hp (And.intro hz hb)
  | cons j L ih =>
    obtain ⟨hp',hz',hb'⟩ := ih
    have hv : barrier (evolve p L) j (z+stepVector δ L) < 1 :=
      (hb' j).trans_lt (sub_lt_self _ (by positivity))
    have ha := prove_claim_25 _ _ _ _ hp' hz' hv
    have he : z+stepVector δ (j::L) = z+stepVector δ L+Pi.single j δ := by
      unfold stepVector
      rw [List.map_cons,List.sum_cons]
      abel
    rw [he]
    refine ⟨nextStable hp' j,aboveAdd ha ?_,?_⟩
    · intro i
      by_cases hi : i=j <;> simp [hi,hd.le]
    intro i
    exact (prove_claim_26 _ _ _ _ _ hp' hz' hd (hb' j) i).2.trans (hb' i)

theorem mixedPositive (h : PencilOf p A) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∑ i, A i = 1) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hb : ∀ i, barrier p i (fun _ => t) ≤ 1-1/δ)
    (r : ℝ) (hr : t+δ ≤ r) : mixed A r ≠ 0 := by
  let L := List.finRange m
  have hu := (evolveBounds (h.stable ha hs) (h.above ha hs ht) hδ hb L).2.1
  have hpos : 0 < valR (evolve p L) (fun _ => r) := by
    have hv := hu (fun _ => r-(t+δ)) (fun _ => sub_nonneg.mpr hr)
    have he : ((fun _ => t)+stepVector δ L)+(fun _ => r-(t+δ)) = (fun _ => r) := by
      unfold L
      rw [allSteps]
      funext i
      simp only [Pi.add_apply]
      ring
    rwa [he] at hv
  rw [prove_claim_21 _ _ _ ha hs,← evolveEvaluation h,evalReal35]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

theorem prove_claim_20 : Audit.A2568.claim_20 := by
  intro d m A ε hd ha hs he
  have hε := positiveTraceScale A hd hs he
  let t := ε+Real.sqrt ε
  let δ := 1+Real.sqrt ε
  have ht : 0 < t := by unfold t;positivity
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨p,hp⟩ := existsPencil A ha
  have hh := Real.sq_sqrt hε.le
  have hv : ε/t = 1-1/δ := by
    field_simp
    unfold t δ
    nlinarith
  have hb (i : Fin m) : barrier p i (fun _ => t) ≤ 1-1/δ := by
    have hu := congrArg Complex.re (hp.initial hs hd ht i)
    rw [Complex.ofReal_re,Complex.div_ofReal_re] at hu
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

end Sub.S8328
