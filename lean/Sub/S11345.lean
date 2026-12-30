import Mathlib
import Audit.A2580

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11345

/- These proofs use the barrier argument previously checked in S11339.
   The local lemmas ibPrevious* reproduce that dependency in this standalone
   file, since the submission format only imports Mathlib and Audit.A2580.
   Only the five theorems named prove_claim_* below are submitted here.

   [REPAIR] Lemma 3.5 concerns a nonempty list of common positive degree:
   the interlacing polynomial has one degree less. We use degree n+1 and
   allow all repeated roots and equality at endpoints. The interlacer may
   be constant when n=0.

   [REPAIR] In the proof of Theorem 4.5, ksmixed.tex L241-253, the child
   weight is already part of q. Thus at the branch being mixed we use
   lambda_t times p_(k+1,t) and normalize by the positive row sum, keeping
   that factor in front. This preserves the sums for fixed initial choices exactly.

   [REPAIR] In Theorem 1.4 and Corollary 1.5 the dimensions and number
   of vectors are positive as in the frozen statements. In dimension zero
   the norm estimate itself is vacuous. An empty list cannot sum to the
   identity in positive dimension. Existence of a tuple in the finite
   positive support is equivalent to positive probability under the product
   law. Equal listed outcomes may be merged or left as separate indices.
   A partition is an indexed coloring and a color may be unused (r can
   exceed m). In ksintro.tex L171 refer to the sampled block index from
   L137, including its sqrt(r) scale. Equal or zero outcomes do not
   create ambiguous membership in the partition.

   For Conjecture 1.2 we give witnesses eta=16 and theta=1. The statement
   asks for universal constants, not any specific optimizing pair. -/

open Audit.A2580

lemma logSlope {m : ℕ} (p : Multi m) (hs : realStable p) (z : Vec m)
    (hz : upper z) (i : Fin m) :
    (MvPolynomial.eval₂ Complex.ofRealHom z (MvPolynomial.pderiv i p) /
      MvPolynomial.eval₂ Complex.ofRealHom z p).im ≤ 0 := by
  let q := linearSlice14 i z p
  have atPoint (a : Multi m) : (linearSlice14 i z a).eval (z i) =
      MvPolynomial.eval₂ Complex.ofRealHom z a := by simp [sliceEval14]
  have nonvanishing (t : ℂ) (ht : 0 < t.im) : q.eval t ≠ 0 := by
    rw [show q = linearSlice14 i z p from rfl, sliceEval14]
    apply hs
    intro j
    by_cases hji : j = i
    · subst j; simpa using ht
    · simpa [hji] using hz j
  have nz := nonvanishing (z i) (hz i)
  have hq : q ≠ 0 := by intro h; simp [h] at nz
  have below (r : ℂ) (hr : r ∈ q.roots) : r.im < (z i).im := by
    have hroot : q.eval r = 0 := (Polynomial.mem_roots hq).mp hr
    exact lt_of_le_of_lt (le_of_not_gt fun h => nonvanishing r h hroot) (hz i)
  have slope := (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero nz
  rw [← atPoint (MvPolynomial.pderiv i p), ← atPoint p, ← sliceDeriv14]
  change (q.derivative.eval (z i) / q.eval (z i)).im ≤ 0
  rw [slope]
  rcases sumNegative14 (z i) q.roots below with h | h
  · rw [h, Complex.zero_im]
  · exact h.le

open scoped ComplexConjugate

lemma pickMirror (z w : ℂ) :
    ‖z - conj w‖ ^ 2 = ‖z - w‖ ^ 2 + 4 * z.im * w.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

lemma pickChartDen {t : ℂ} (ht : ‖t‖ < 1) : 1 - t ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  rw [← e, norm_one] at ht
  exact lt_irrefl _ ht

noncomputable def pickChart (w t : ℂ) := (w - t * conj w) / (1-t)

lemma pickChartUpper {w t : ℂ} (hw : 0 < w.im) (ht : ‖t‖ < 1) :
    0 < (pickChart w t).im := by
  let u := pickChart w t
  have e : u - w = t * (u - conj w) := by
    have h := pickChartDen ht
    unfold u pickChart
    field_simp
    ring
  have hn : u - conj w ≠ 0 := by
    intro h
    rw [h, mul_zero] at e
    have he := congrArg Complex.im ((sub_eq_zero.mp e).symm.trans (sub_eq_zero.mp h))
    rw [Complex.conj_im] at he
    linarith
  have hlt : ‖u-w‖ < ‖u - conj w‖ := by
    rw [e, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) ht
  have hs := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt
  rw [pickMirror] at hs
  change 0 < u.im
  by_contra! h
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h hw.le]

lemma pickChartParam {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖(z-w)/(z-conj w)‖ < 1 ∧ pickChart w ((z-w)/(z-conj w)) = z := by
  have lt : ‖z-w‖ < ‖z-conj w‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), pickMirror]
    exact lt_add_of_pos_right _ (by positivity)
  have hp := (norm_nonneg _).trans_lt lt
  have ht : ‖(z-w)/(z-conj w)‖ < 1 := by
    rw [norm_div, div_lt_one hp]
    exact lt
  refine ⟨ht, ?_⟩
  rw [pickChart, div_eq_iff (pickChartDen ht)]
  have h := norm_pos_iff.mp hp
  field_simp
  ring

/- Move the reflected point upwards by a positive amount. This keeps
   the denominator nonzero even when the original image meets the real axis. -/
lemma pickBuffer {a b : ℂ} {ε : ℝ} (ha : a.im ≤ 0) (hb : b.im ≤ 0) (he : 0 < ε) :
    a - (conj b + ε * Complex.I) ≠ 0 ∧
      ‖a - b‖ ≤ ‖a - (conj b + ε * Complex.I)‖ := by
  constructor
  · intro h
    have e := congrArg Complex.im (sub_eq_zero.mp h)
    simp at e
    linarith
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb,
      mul_nonpos_of_nonneg_of_nonpos he.le ha, mul_nonpos_of_nonneg_of_nonpos he.le hb]

lemma pickDiskEstimate (F : ℂ → ℂ) (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hs : ∀ z : ℂ, 0 < z.im → (F z).im ≤ 0) {w t : ℂ}
    (hw : 0 < w.im) (ht : ‖t‖ < 1) :
    ‖F (pickChart w t) - F w‖ ≤ ‖t‖ * ‖F (pickChart w t) - conj (F w)‖ := by
  apply le_of_forall_pos_le_add
  intro ε he
  let D := conj (F w) + ε * Complex.I
  let G (u : ℂ) := (F (pickChart w u) - F w) / (F (pickChart w u) - D)
  have h0 : G 0 = 0 := by simp [G, pickChart]
  have hp (u : ℂ) (hu : ‖u‖ < 1) :=
    pickBuffer (hs _ (pickChartUpper hw hu)) (hs _ hw) he
  have hdiff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    intro u hu
    have lt := mem_ball_zero_iff.mp hu
    have dc : DifferentiableAt ℂ (pickChart w) u := by
      unfold pickChart
      exact ((differentiableAt_const _).sub
        (differentiableAt_id.mul_const _)).div
          ((differentiableAt_const _).sub differentiableAt_id) (pickChartDen lt)
    have dg := (hd _ (pickChartUpper hw lt)).comp u dc
    exact ((dg.sub_const (F w)).div (dg.sub_const D) (hp u lt).1).differentiableWithinAt
  have hmaps : Set.MapsTo G (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro u hu
    have h := hp u (mem_ball_zero_iff.mp hu)
    unfold G
    rw [Metric.mem_closedBall, dist_zero_right, norm_div]
    exact (div_le_one (norm_pos_iff.mpr h.1)).mpr h.2
  have h := Complex.norm_le_norm_of_mapsTo_ball hdiff hmaps h0 ht
  unfold G at h
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hp t ht).1)] at h
  apply h.trans
  have b : ‖F (pickChart w t) - D‖ ≤ ‖F (pickChart w t) - conj (F w)‖ + ε := by
    unfold D
    rw [← sub_sub]
    exact (norm_sub_le _ _).trans (by simp [abs_of_pos he])
  exact (mul_le_mul_of_nonneg_left b (norm_nonneg t)).trans (by
    rw [mul_add]
    exact add_le_add_right (mul_le_of_le_one_left he.le ht.le) _)

lemma halfPick (F : ℂ → ℂ) (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hs : ∀ z : ℂ, 0 < z.im → (F z).im ≤ 0) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖F z - F w‖ ^ 2 * z.im * w.im ≤ ‖z - w‖ ^ 2 * (F z).im * (F w).im := by
  obtain ⟨ht, he⟩ := pickChartParam hz hw
  have h := pickDiskEstimate F hd hs hw ht
  have hp : 0 < ‖z - conj w‖ := by
    rw [norm_pos_iff]
    intro h0
    have e := congrArg Complex.im (sub_eq_zero.mp h0)
    rw [Complex.conj_im] at e
    linarith
  rw [he, norm_div, div_mul_eq_mul_div, le_div_iff₀ hp] at h
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, pickMirror, pickMirror] at hsq
  linarith only [hsq]

lemma rayAntitoneOn {S : Set ℝ} {F : ℝ → ℝ} (hc : Convex ℝ S)
    (hd : ∀ x ∈ S, ∃ p : ℝ, HasDerivAt F p x ∧ p ≤ 0) : AntitoneOn F S := by
  refine antitoneOn_of_deriv_nonpos hc ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hp, _⟩ := hd x hx
    exact hp.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, hp, _⟩ := hd x (interior_subset hx)
    exact hp.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_, hp, hle⟩ := hd x (interior_subset hx)
    exact hp.deriv.symm ▸ hle

open Filter Set in
open scoped Topology in
lemma raySecant (f d : ℝ → ℝ) (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (d x) x)
    (hs : ∀ x : ℝ, 0 ≤ x → d x ≤ 0)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (f x - f y)^2 ≤ (x-y)^2 * d x * d y)
    (ha : AntitoneOn f (Ici 0)) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
    f x - f y ≤ -d x * (y - x) := by
  have hy := hx.trans hxy.le
  have hdx := neg_nonneg.mpr (hs x hx)
  by_cases hc : f y < f x
  case neg =>
    exact (sub_nonpos.mpr (le_of_not_gt hc)).trans
      (mul_nonneg hdx (sub_nonneg.mpr hxy.le))
  let F := fun u : ℝ => -d x / (f x - f u) - 1 / (u - x)
  have hgap (u : ℝ) (hu : y ≤ u) : 0 < f x - f u :=
    sub_pos.mpr ((ha hy (hy.trans hu) hu).trans_lt hc)
  have hm : AntitoneOn F (Ici y) := by
    apply rayAntitoneOn (convex_Ici y)
    intro u hu
    have hu' : y ≤ u := hu
    have hxu := sub_pos.mpr (hxy.trans_le hu')
    have hfu := hgap u hu'
    have h₁ := (hasDerivAt_const u (-d x)).fun_div
      ((hd u (hy.trans hu')).const_sub (f x)) hfu.ne'
    have h₂ := (hasDerivAt_const u (1 : ℝ)).fun_div
      ((hasDerivAt_id' u).sub_const x) hxu.ne'
    refine ⟨_, h₁.sub h₂, ?_⟩
    simp only [zero_mul, zero_sub, neg_mul_neg, one_mul, sub_nonpos]
    rw [div_le_div_iff₀ (pow_pos hfu 2) (pow_pos hxu 2)]
    nlinarith only [h x u hx (hy.trans hu')]
  have hlim : Tendsto (fun u : ℝ => -(1 / u)) atTop (𝓝 0) := by
    simpa only [one_div, neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hF : 0 ≤ F y := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop y] with u hu
    have he : y ≤ x + u := hu.trans (le_add_of_nonneg_left hx)
    apply le_trans _ (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr he) he)
    dsimp [F]
    rw [add_sub_cancel_left]
    linarith only [div_nonneg hdx (hgap _ he).le]
  have he := sub_nonneg.mp hF
  simpa only [one_mul] using
    (div_le_div_iff₀ (sub_pos.mpr hxy) (hgap y le_rfl)).mp he

open Filter Set in
open scoped Topology in
lemma rayConvex (f d : ℝ → ℝ) (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (d x) x)
    (hs : ∀ x : ℝ, 0 ≤ x → d x ≤ 0)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (f x - f y)^2 ≤ (x-y)^2 * d x * d y)
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 ∧ f t ≤ f 0 + t * d t := by
  have ha : AntitoneOn f (Ici 0) :=
    rayAntitoneOn (convex_Ici 0) (fun x hx => ⟨_, hd x hx, hs x hx⟩)
  refine ⟨ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht, ?_⟩
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  let F := fun x : ℝ => (f x - f t) / (t - x)
  have hm : AntitoneOn F (Ico 0 t) := by
    apply rayAntitoneOn (convex_Ico 0 t)
    intro x hx
    have hx' : 0 < t - x := sub_pos.mpr hx.2
    refine ⟨_, ((hd x hx.1).sub_const (f t)).fun_div
      ((hasDerivAt_id' x).const_sub t) hx'.ne', ?_⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [raySecant f d hd hs h ha x t hx.1 hx.2]) (sq_nonneg _)
  have hl : Tendsto F (𝓝[<] t) (𝓝 (-d t)) := by
    have he := ((hasDerivAt_iff_tendsto_slope_left_right.mp (hd t ht)).1).neg
    simpa only [F, slope_fun_def_field, ← div_neg, neg_sub] using he
  have hle : -d t ≤ F 0 := by
    apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT ht'] with x hx
    exact hm ⟨le_rfl, ht'⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
  simp only [F, sub_zero] at hle
  nlinarith only [(le_div_iff₀ ht').mp hle]

open Filter Topology

/- Rotating the input by I and the output by -I preserves the derivative.
   The real part of the rotated output is the original imaginary part. -/
lemma imagSlope (F : ℂ → ℂ) (f : ℝ → ℝ) (h : ∀ t : ℝ, F t = (f t : ℂ))
    (x : ℝ) (hd : DifferentiableAt ℂ F (x : ℂ)) :
    HasDerivAt f (deriv f x) x ∧
      Tendsto (fun v : ℝ => (F (x + (v : ℂ) * Complex.I)).im / v)
        (𝓝[>] 0) (𝓝 (deriv f x)) := by
  have hr : HasDerivAt f (deriv F (x : ℂ)).re x := by
    simpa [h] using hd.hasDerivAt.real_of_complex
  have hp : HasDerivAt (fun t : ℂ => (x : ℂ) + t * Complex.I) Complex.I ((0 : ℝ) : ℂ) := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const Complex.I).const_add (x : ℂ))
  have hc : HasDerivAt (fun t : ℂ => F (x + t * Complex.I))
      (deriv F (x : ℂ) * Complex.I) ((0 : ℝ) : ℂ) := by
    have hg : HasDerivAt F (deriv F (x : ℂ)) (x + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hd.hasDerivAt
    exact hg.comp ((0 : ℝ) : ℂ) hp
  have hv : HasDerivAt (fun v : ℝ => (F (x + (v : ℂ) * Complex.I)).im)
      (deriv F (x : ℂ)).re 0 := by
    simpa [Complex.mul_im, Complex.mul_re] using (hc.mul_const (-Complex.I)).real_of_complex
  rw [hr.deriv]
  refine ⟨hr, ?_⟩
  simpa [h, smul_eq_mul, div_eq_inv_mul] using hv.tendsto_slope_zero_right

open Filter Topology MvPolynomial Audit.A2580

variable {m : ℕ}

noncomputable def raised (z : RV m) (j : Fin m) (ε : ℝ) (u : ℂ) : Vec m :=
  fun k => (z k:ℂ) + (ε:ℂ)*Complex.I + if k=j then u else 0

noncomputable def lineVal (p : Multi m) (z : RV m) (j : Fin m) (ε : ℝ) (u : ℂ) : ℂ :=
  MvPolynomial.eval₂ Complex.ofRealHom (raised z j ε u) p

noncomputable def ratio (p : Multi m) (z : RV m) (i j : Fin m) (ε : ℝ) (u : ℂ) : ℂ :=
  lineVal (pderiv i p) z j ε u / lineVal p z j ε u

lemma raisedUpper {z : RV m} {j : Fin m} {ε : ℝ} {u : ℂ}
    (he : 0 < ε) (hu : 0 < u.im) : upper (raised z j ε u) := by
  intro k
  by_cases h : k = j <;> simp [raised,h,he]
  linarith

lemma lineValDiff (p : Multi m) (z : RV m) (j : Fin m) (ε : ℝ) :
    Differentiable ℂ (fun u => lineVal p z j ε u) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [lineVal,eval₂_C]; exact differentiable_const _
  | add p q hp hq =>
    simp only [lineVal,eval₂_add] at *
    exact hp.add hq
  | mul_X p k hp =>
    simp only [lineVal,eval₂_mul,eval₂_X] at *
    apply hp.mul
    by_cases e : k = j <;> simp [raised,e]
    fun_prop

lemma lineValCont (p : Multi m) (z : RV m) (j : Fin m) (u : ℂ) :
    Continuous (fun ε : ℝ => lineVal p z j ε u) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineVal]; exact continuous_const
  | add p q hp hq =>
    simp only [lineVal,eval₂_add] at *
    exact hp.add hq
  | mul_X p k hp =>
    simp only [lineVal,eval₂_mul,eval₂_X] at *
    apply hp.mul
    by_cases e : k = j <;> simp [raised,e] <;> fun_prop

lemma lineValReal (p : Multi m) (z : RV m) (j : Fin m) (t : ℝ) :
    lineVal p z j 0 (t:ℂ) = (valR p (z + Pi.single j t) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineVal,valR]
  | add p q hp hq =>
    simp only [lineVal,valR,eval₂_add,map_add,Complex.ofReal_add] at *
    rw [hp,hq]
  | mul_X p k hp =>
    simp only [lineVal,valR,eval₂_mul,map_mul,Complex.ofReal_mul,eval₂_X,eval_X] at *
    rw [hp]
    by_cases e : k=j <;> simp [raised,e]

lemma ratioReal (p : Multi m) (z : RV m) (i j : Fin m) (x : ℝ) :
    ratio p z i j 0 x = (barrier p i (z + Pi.single j x) : ℂ) := by
  rw [ratio,lineValReal,lineValReal,barrier,Complex.ofReal_div]

lemma over_nz (p : Multi m) (z : RV m) (j : Fin m) (hp : isAbove p z)
    (x : ℝ) (hx : 0 ≤ x) : lineVal p z j 0 x ≠ 0 := by
  rw [lineValReal]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  apply hp
  intro k
  by_cases e : k = j <;> simp [e,hx]

lemma ratioDiff (p : Multi m) (z : RV m) (i j : Fin m) (ε : ℝ) (u : ℂ)
    (hn : lineVal p z j ε u ≠ 0) : DifferentiableAt ℂ (ratio p z i j ε) u :=
  (lineValDiff (pderiv i p) z j ε u).div (lineValDiff p z j ε u) hn

lemma ratioLimit (p : Multi m) (z : RV m) (i j : Fin m) (u : ℂ)
    (hn : lineVal p z j 0 u ≠ 0) :
    Tendsto (fun ε : ℝ => ratio p z i j ε u) (𝓝[>] 0) (𝓝 (ratio p z i j 0 u)) :=
  ((lineValCont (pderiv i p) z j u).continuousAt.div
    (lineValCont p z j u).continuousAt hn).tendsto.mono_left nhdsWithin_le_nhds

lemma ratioSign (p : Multi m) (z : RV m) (i j : Fin m) (hs : realStable p)
    (u : ℂ) (hu : 0 < u.im) (hn : lineVal p z j 0 u ≠ 0) :
    (ratio p z i j 0 u).im ≤ 0 := by
  apply le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (ratioLimit p z i j u hn))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact logSlope p hs (raised z j ε u) (raisedUpper hε hu) i

lemma ratioPick (p : Multi m) (z : RV m) (i j : Fin m) (hs : realStable p)
    (u v : ℂ) (hu : 0 < u.im) (hv : 0 < v.im)
    (hpu : lineVal p z j 0 u ≠ 0) (hpv : lineVal p z j 0 v ≠ 0) :
    ‖ratio p z i j 0 u - ratio p z i j 0 v‖ ^ 2 * u.im * v.im ≤
    ‖u - v‖ ^ 2 * (ratio p z i j 0 u).im * (ratio p z i j 0 v).im := by
  have a := ratioLimit p z i j u hpu
  have b := ratioLimit p z i j v hpv
  refine le_of_tendsto_of_tendsto
    ((((a.sub b).norm.pow 2).mul tendsto_const_nhds).mul tendsto_const_nhds)
    ((tendsto_const_nhds.mul (Complex.continuous_im.continuousAt.tendsto.comp a)).mul
      (Complex.continuous_im.continuousAt.tendsto.comp b)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hd (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ (ratio p z i j ε) w :=
    ratioDiff p z i j ε w (hs _ (raisedUpper hε hw))
  exact halfPick (ratio p z i j ε) hd
    (fun w hw => logSlope p hs _ (raisedUpper hε hw) i) u v hu hv

noncomputable def vert (x v : ℝ) : ℂ := (x:ℂ)+(v:ℂ)*Complex.I

lemma vert_im (x v : ℝ) : (vert x v).im = v := by simp [vert]

lemma tend_vert (x : ℝ) : Tendsto (vert x) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
  have h : Continuous (vert x) := by unfold vert; fun_prop
  simpa [vert] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

lemma above_vert (p : Multi m) (z : RV m) (j : Fin m) (hp : isAbove p z)
    (x : ℝ) (hx : 0 ≤ x) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), lineVal p z j 0 (vert x v) ≠ 0 := by
  exact (((lineValDiff p z j 0).continuous.tendsto _).comp (tend_vert x)).eventually
    (eventually_ne_nhds (over_nz p z j hp x hx))

lemma pickBoundary (p : Multi m) (z : RV m) (i j : Fin m)
    (hs : realStable p) (hp : isAbove p z) :
    let f := fun x : ℝ => barrier p i (z + Pi.single j x)
    (∀ x, 0 ≤ x → HasDerivAt f (deriv f x) x) ∧
    (∀ x, 0 ≤ x → deriv f x ≤ 0) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → (f x - f y)^2 ≤ (x-y)^2 * deriv f x * deriv f y) := by
  intro f
  let F := ratio p z i j 0
  have dif (x : ℝ) (hx : 0 ≤ x) : DifferentiableAt ℂ F (x:ℂ) :=
    ratioDiff p z i j 0 _ (over_nz p z j hp x hx)
  have vals : ∀ x : ℝ, F x = (f x:ℂ) := ratioReal p z i j
  have im (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun v : ℝ => (F (vert x v)).im / v) (𝓝[>] 0) (𝓝 (deriv f x)) :=
    (imagSlope F f vals x (dif x hx)).2
  refine ⟨fun x hx => (imagSlope F f vals x (dif x hx)).1, ?_, ?_⟩
  · intro x hx
    apply le_of_tendsto (im x hx)
    filter_upwards [above_vert p z j hp x hx,self_mem_nhdsWithin] with v hv hv0
    have t : 0 < v := hv0
    exact div_nonpos_of_nonpos_of_nonneg
      (ratioSign p z i j hs _ (by rw [vert_im]; exact t) hv) t.le
  · intro x y hx hy
    have lim (a : ℝ) (ha : 0 ≤ a) :
        Tendsto (fun v => F (vert a v)) (𝓝[>] 0) (𝓝 ((f a:ℝ):ℂ)) := by
      rw [← vals]
      exact (dif a ha).continuousAt.tendsto.comp (tend_vert a)
    have sq : Tendsto (fun v => ‖F (vert x v) - F (vert y v)‖ ^ 2)
        (𝓝[>] 0) (𝓝 ((f x - f y)^2)) := by
      simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
        ((lim x hx).sub (lim y hy)).norm.pow 2
    refine le_of_tendsto_of_tendsto sq ((tendsto_const_nhds.mul (im x hx)).mul (im y hy)) ?_
    filter_upwards [above_vert p z j hp x hx,above_vert p z j hp y hy,self_mem_nhdsWithin]
      with v hv hw hv0
    have t : 0 < v := hv0
    have e := ratioPick p z i j hs (vert x v) (vert y v)
      (by rw [vert_im]; exact t) (by rw [vert_im]; exact t) hv hw
    have diff : vert x v - vert y v = ((x-y:ℝ):ℂ) := by simp [vert]
    rw [vert_im,vert_im,diff,Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
    change ‖F (vert x v) - F (vert y v)‖^2 ≤
      (x-y)^2 * ((F (vert x v)).im/v) * ((F (vert y v)).im/v)
    field_simp
    change ‖F (vert x v) - F (vert y v)‖^2 * v * v ≤
      (x-y)^2 * (F (vert x v)).im * (F (vert y v)).im at e
    nlinarith only [e]

theorem ibPrevious24 : Audit.A2580.claim_24 := by
  -- L115-123 include both equal and distinct coordinates, and the zero displacement.
  -- At the right endpoint the coordinate derivative is the derivative along this same ray.
  intro m p z hs hp i j δ hδ
  obtain ⟨a,b,c⟩ := pickBoundary p z i j hs hp
  have t := rayConvex _ _ a b c δ hδ
  simpa only [Pi.single_zero,add_zero] using t

open Audit.A2580

lemma barrierNextShift {m : ℕ} {p : Multi m} {z : RV m}
    (hz : isAbove p z) {u : RV m} (hu : 0 ≤ u) : isAbove p (z + u) := by
  intro t ht
  rw [add_assoc]
  exact hz (u + t) (fun i => add_nonneg (hu i) (ht i))

-- Move along finitely many coordinates, retaining the upper-root condition
-- at each intermediate point.
lemma barrierNextMonotone (h24 : Audit.A2580.claim_24) {m : ℕ} {p : Multi m}
    {z : RV m} (hp : realStable p) (hz : isAbove p z) (i : Fin m)
    (t : RV m) (ht : ∀ j, 0 ≤ t j) : barrier p i (z + t) ≤ barrier p i z := by
  let v : Fin m → RV m := fun j => Pi.single j (t j)
  have hs (s : Finset (Fin m)) : barrier p i (z + ∑ j ∈ s, v j) ≤ barrier p i z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hu : 0 ≤ ∑ k ∈ s, v k :=
        Finset.sum_nonneg (fun k _ => Pi.single_nonneg.mpr (ht k))
      rw [Finset.sum_insert hj, add_comm (v j), ← add_assoc]
      exact (h24 m p _ hp (barrierNextShift hz hu) i j (t j) (ht j)).1.trans ih
  simpa only [v, Finset.univ_sum_single] using hs Finset.univ

lemma barrierNextAbove (h24 : Audit.A2580.claim_24) : Audit.A2580.claim_25 := by
  intro m p z i hp hz hlt t ht
  have hb := (barrierNextMonotone h24 hp hz i t ht).trans_lt hlt
  have hd := (div_lt_one (hz t ht)).mp hb
  rw [valR, map_sub]
  exact sub_pos.mpr hd

lemma barrierNextValDeriv {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (δ : ℝ) :
    HasDerivAt (fun s : ℝ => valR p (z + Pi.single j s))
      (valR (MvPolynomial.pderiv j p) (z + Pi.single j δ)) δ := by
  unfold valR
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const δ a)
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p k hp =>
    have hx : HasDerivAt (fun s : ℝ => (z + Pi.single j s : RV m) k)
        (MvPolynomial.eval (z + Pi.single j δ) (MvPolynomial.pderiv j (MvPolynomial.X k))) δ := by
      by_cases e : k = j
      · subst k
        simpa using (hasDerivAt_id' δ).const_add (z j)
      · simpa [Pi.single_eq_of_ne e, MvPolynomial.pderiv_X_of_ne e] using
          (hasDerivAt_const δ (z k))
    simpa only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X]
      using hp.fun_mul hx

-- Multiply by the positive barrier gap. This form remains valid when
-- the directional derivative vanishes.
lemma barrierNextIdentity {m : ℕ} (p : Multi m) (z : RV m) (i j : Fin m) (δ : ℝ)
    (hpos : valR p (z + Pi.single j δ) ≠ 0)
    (hne : valR (p - MvPolynomial.pderiv j p) (z + Pi.single j δ) ≠ 0) :
    let w := z + Pi.single j δ
    barrier (p - MvPolynomial.pderiv j p) i w * (1 - barrier p j w) =
      barrier p i w * (1 - barrier p j w) -
        deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ := by
  let w := z + Pi.single j δ
  have he := ((barrierNextValDeriv (MvPolynomial.pderiv i p) z j δ).fun_div
    (barrierNextValDeriv p z j δ) hpos).deriv
  have halg (a b c d : ℝ) (ha : a ≠ 0) (hac : a - c ≠ 0) :
      (b - d) / (a - c) * (1 - c / a) =
        b / a * (1 - c / a) - (d * a - b * c) / a ^ 2 := by
    field_simp
    ring
  dsimp only [barrier]
  rw [he, map_sub, MvPolynomial.pderiv_comm i j]
  simp only [valR, map_sub] at hpos hne ⊢
  exact halg _ _ _ _ hpos hne

lemma barrierNext (h24 : Audit.A2580.claim_24) :
    Audit.A2580.claim_25 ∧ Audit.A2580.claim_26 := by
  have h25 := barrierNextAbove h24
  refine ⟨h25, ?_⟩
  intro m p z j δ hp hz hd hj i
  let w := z + Pi.single j δ
  have hs : 0 ≤ (Pi.single j δ : RV m) := Pi.single_nonneg.mpr hd.le
  have hrec : 0 < 1 / δ := one_div_pos.mpr hd
  have hlt : barrier p j z < 1 := hj.trans_lt (sub_lt_self _ hrec)
  have hn := (h25 m p z j hp hz hlt (Pi.single j δ) hs).ne'
  have hpos := (hz (Pi.single j δ) hs).ne'
  refine ⟨hn, ?_⟩
  have hb : 1 / δ ≤ 1 - barrier p j w := by
    have hle : barrier p j w ≤ 1 - 1 / δ := (h24 m p z hp hz j j δ hd.le).1.trans hj
    linarith only [hle]
  have hid := barrierNextIdentity p z i j δ hpos hn
  have hmono : barrier p i w ≤ barrier p i z := (h24 m p z hp hz i j δ hd.le).1
  have htan := (h24 m p z hp hz i j δ hd.le).2
  have hdif : (barrier p i w - barrier p i z) * (1 - barrier p j w) ≤
      deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ := by
    refine (mul_le_mul_of_nonpos_left hb (sub_nonpos.mpr hmono)).trans ?_
    rw [← div_eq_mul_one_div, div_le_iff₀ hd, mul_comm]
    exact sub_le_iff_le_add'.mpr htan
  apply le_of_mul_le_mul_right _ (hrec.trans_le hb)
  rw [hid]
  rw [sub_mul] at hdif
  exact sub_le_comm.mp hdif

theorem ibPrevious25 : Audit.A2580.claim_25 := by
  -- [REPAIR] L319 uses x+t for the last localization, where the lemma and the
  -- preceding inequality both use z+t. The same point z+t is used throughout.
  exact (barrierNext ibPrevious24).1

theorem ibPrevious26 : Audit.A2580.claim_26 := by
  -- [REPAIR] The displayed barrier requires a nonzero denominator. This is proved
  -- using L334 and monotonicity. The printed proof at L391 uses i where the
  -- transformed polynomial and L394 require j. We keep the statement L331-340
  -- and do not cancel the mixed derivative, which can vanish.
  exact (barrierNext ibPrevious24).2

open Audit.A2580 Matrix
open scoped ComplexOrder

/- Conjugating the coefficients of a Hermitian matrix pencil transposes
   its matrix of polynomials. Hence the determinant has real coefficients.
   This argument needs no normalization of the sum of the matrices. -/
lemma mssPencil {d m : ℕ} (A : Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef)
    (hu : ∑ i, A i = 1) :
    ∃ p : Multi m, ∀ z : Vec m,
      MvPolynomial.eval₂ Complex.ofRealHom z p = (∑ i, z i • A i).det := by
  have _normalization := hu
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) ℂ) :=
    Matrix.of fun j k => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i j k)
  have ht : (MvPolynomial.map (starRingEnd ℂ)).mapMatrix M = Mᵀ := by
    ext j k : 1
    change MvPolynomial.map (starRingEnd ℂ) (M j k) = M k j
    simp only [M, Matrix.of_apply, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show starRingEnd ℂ (A i j k) = A i k j from (ha i).isHermitian.apply k j]
  have hc : MvPolynomial.map (starRingEnd ℂ) M.det = M.det := by
    rw [RingHom.map_det, ht, det_transpose]
  let p : Multi m := ∑ s ∈ M.det.support, MvPolynomial.monomial s (M.det.coeff s).re
  have hp : MvPolynomial.map Complex.ofRealHom p = M.det := by
    unfold p
    rw [map_sum]
    apply Eq.trans _ M.det.as_sum.symm
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.map_monomial]
    congr 1
    apply Complex.conj_eq_iff_re.mp
    exact (MvPolynomial.coeff_map (starRingEnd ℂ) M.det s).symm.trans
      (congrArg (fun q : MvPolynomial (Fin m) ℂ => q.coeff s) hc)
  refine ⟨p, fun z => ?_⟩
  rw [MvPolynomial.eval₂_eq_eval_map, hp, RingHom.map_det]
  congr 1
  ext j k
  change MvPolynomial.eval z (M j k) = _
  simp [M, Matrix.sum_apply]

open Audit.A2580 Matrix

lemma mssTraceLin {d : ℕ} (B : Mat d) (x : ℂ) :
    linDet17 (x • (1 : Mat d)) B * x =
    (x • (1 : Mat d)).det * trace B := by
  have hzero (σ : Equiv.Perm (Fin d)) (hσ : σ ≠ 1) (i : Fin d) :
      (∏ j ∈ Finset.univ.erase i, (x • (1 : Mat d)) (σ j) j) = 0 := by
    have hmove : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! h
      apply hσ
      apply Equiv.ext
      intro j
      change σ j = j
      by_cases hj : j = i
      · subst j
        by_contra hi
        exact hi (σ.injective (h (σ i) hi))
      · exact h j hj
    obtain ⟨j,hj,hm⟩ := hmove
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
      (by simp [hm])
  unfold linDet17
  rw [Finset.sum_eq_single 1]
  · simp only [map_one,Units.val_one,Int.cast_one,one_mul,Equiv.Perm.one_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,Matrix.det_smul,Matrix.det_one,
      Matrix.trace,Matrix.diag_apply]
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_right_comm,Finset.prod_erase_mul _ (fun _ => x) hi]
    simp
  · intro σ _ hσ
    simp only [hzero σ hσ,zero_mul,Finset.sum_const_zero,mul_zero]
  · simp

lemma mssTrace {d m : ℕ} (A : Fin m → Mat d) (hu : ∑ i, A i = 1)
    (p : Multi m)
    (he : ∀ z : Vec m, MvPolynomial.eval₂ Complex.ofRealHom z p = (∑ i, z i • A i).det)
    (t : ℝ) (ht : 0 < t) (i : Fin m) :
    (barrier p i (fun _ => t) : ℂ) = trace (A i) / (t:ℂ) := by
  let z : Vec m := fun _ => t
  let D : Mat d := (t:ℂ) • (1 : Mat d)
  have hD : D.det ≠ 0 := by
    have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    simp [D,pow_ne_zero _ hn]
  have hv (a : Multi m) : (linearSlice14 i z a).eval (t:ℂ) =
      (valR a (fun _ => t):ℂ) := by
    simpa using sliceReal35 i a (fun _ => t) t
  have hz (u : ℂ) : (linearSlice14 i z p).eval ((t:ℂ) + u) =
      (D + u • A i).det := by
    rw [sliceEval14,he]
    congr 1
    calc
      _ = ∑ j, ((t:ℂ) • A j + if j=i then u • A i else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst j; simp [add_smul]
        · simp [hj,z]
      _ = D + u • A i := by rw [Finset.sum_add_distrib,← Finset.smul_sum,hu]; simp [D]
  have hd := shiftPolyD (linearSlice14 i z p) (t:ℂ)
  simp_rw [hz] at hd
  have hd' := hd.unique (detDeriv17 D (A i))
  rw [sliceDeriv14,hv] at hd'
  have h0 := hz 0
  rw [add_zero,hv,zero_smul,add_zero] at h0
  rw [barrier, Complex.ofReal_div, hd',h0,
    div_eq_div_iff hD (Complex.ofReal_ne_zero.mpr ht.ne')]
  exact (mssTraceLin (A i) (t:ℂ)).trans (mul_comm _ _)

open Audit.A2580

-- The one-variable slice argument works at any chosen coordinate.
lemma mssInductStable {m : ℕ} (p : Multi m) (hp : realStable p) (i : Fin m) :
    realStable (p - MvPolynomial.pderiv i p) := by
  intro z hz
  let q := linearSlice14 i z p
  have hval (a : Multi m) : (linearSlice14 i z a).eval (z i) =
      MvPolynomial.eval₂ Complex.ofRealHom z a := by simp [sliceEval14]
  have nz : q.eval (z i) ≠ 0 := by unfold q; rw [hval]; exact hp _ hz
  have hr : ∀ r ∈ q.roots, r.im < (z i).im := by
    intro r hr
    have qr : q.eval r = 0 := (Polynomial.mem_roots (by intro e; simp [e] at nz)).mp hr
    rw [show q = linearSlice14 i z p from rfl, sliceEval14] at qr
    by_contra! bad
    apply hp _ _ qr
    intro j
    by_cases hj : j = i
    · subst j; simpa using (hz i).trans_le bad
    · simpa [hj] using hz j
  have e := (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero nz
  intro bad
  have eq : q.eval (z i) = q.derivative.eval (z i) := by
    unfold q
    rw [sliceDeriv14, hval, hval]
    change MvPolynomial.eval₂Hom Complex.ofRealHom z (p - MvPolynomial.pderiv i p) = 0 at bad
    rw [map_sub] at bad
    exact sub_eq_zero.mp bad
  rw [← eq, div_self nz] at e
  rcases sumNegative14 (z i) q.roots hr with l | l <;> rw [← e] at l <;> simp at l

lemma mssInductEval {m : ℕ} (p : Multi m) (i : Fin m) (u : Vec m) :
    MvPolynomial.eval₂ Complex.ofRealHom u (p - MvPolynomial.pderiv i p) =
      varAct i (fun w => MvPolynomial.eval₂ Complex.ofRealHom w p) u := by
  have he (t : ℂ) : (linearSlice14 i u p).eval (u i + t) =
      MvPolynomial.eval₂ Complex.ofRealHom (u + Pi.single i t) p := by
    rw [sliceEval14]
    have hu : Function.update u i (u i + t) = u + Pi.single i t := by
      ext j
      by_cases h : j = i
      · subst j; simp
      · simp [h]
    rw [hu]
  have hd := ((linearSlice14 i u p).hasDerivAt (u i + 0)).comp (0 : ℂ)
    ((hasDerivAt_id' (0 : ℂ)).const_add (u i))
  simp only [Function.comp_def, he, mul_one, add_zero] at hd
  simp only [sliceDeriv14, sliceEval14, Function.update_eq_self] at hd
  rw [varAct, hd.deriv]
  exact map_sub (MvPolynomial.eval₂Hom Complex.ofRealHom u) _ _

-- For every suffix, move precisely those coordinates whose operators
-- have already been applied. Keep the same bound for all barriers.
lemma mssInduct (h25 : Audit.A2580.claim_25) (h26 : Audit.A2580.claim_26)
    {m : ℕ} (p : Multi m) (z : RV m) (δ : ℝ) (hd : 0 < δ)
    (hs : realStable p) (hp : isAbove p z) (hb : ∀ i, barrier p i z ≤ 1 - 1/δ) :
    ∃ q : Multi m, isAbove q (fun k => z k + δ) ∧ ∀ u : Vec m,
      MvPolynomial.eval₂ Complex.ofRealHom u q =
        ((List.finRange m).foldr varAct (fun w => MvPolynomial.eval₂ Complex.ofRealHom w p)) u := by
  let point := fun (l : List (Fin m)) (k : Fin m) => if k ∈ l then z k + δ else z k
  let F := fun w => MvPolynomial.eval₂ Complex.ofRealHom w p
  have step (l : List (Fin m)) (hn : l.Nodup) :
      ∃ q : Multi m, realStable q ∧ isAbove q (point l) ∧
        (∀ i, barrier q i (point l) ≤ 1 - 1/δ) ∧
        (fun w => MvPolynomial.eval₂ Complex.ofRealHom w q) = l.foldr varAct F := by
    induction l with
    | nil =>
      have he : point [] = z := by funext i; simp [point]
      rw [he]
      exact ⟨p, hs, hp, hb, rfl⟩
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
      obtain ⟨q, hq, ha, hbq, he⟩ := ih hl
      have hpt : point (i :: l) = point l + Pi.single i δ := by
        funext k
        by_cases hk : k = i
        · subst k; simp [point, hi]
        · simp [point, hk]
      rw [hpt]
      refine ⟨q - MvPolynomial.pderiv i q, mssInductStable q hq i, ?_, ?_, ?_⟩
      · have hlt : barrier q i (point l) < 1 :=
          (hbq i).trans_lt (sub_lt_self _ (one_div_pos.mpr hd))
        have hqa := h25 m q (point l) i hq ha hlt
        have hδ : 0 ≤ (Pi.single i δ : RV m) := Pi.single_nonneg.mpr hd.le
        intro t ht
        rw [add_assoc]
        exact hqa _ (fun j => add_nonneg (hδ j) (ht j))
      · intro j
        exact (h26 m q (point l) i δ hq ha hd (hbq i) j).2.trans (hbq j)
      · rw [List.foldr_cons, ← he]
        exact funext (mssInductEval q i)
  obtain ⟨q, _, ha, _, he⟩ := step (List.finRange m) (List.nodup_finRange m)
  refine ⟨q, ?_, fun u => congrFun he u⟩
  simpa [point] using ha

open Audit.A2580 Matrix
open scoped ComplexOrder

lemma mssStable {d m : ℕ} (A : Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef)
    (hu : ∑ i, A i = 1) (p : Multi m)
    (he : ∀ z : Vec m, MvPolynomial.eval₂ Complex.ofRealHom z p = (∑ i, z i • A i).det) :
    realStable p := by
  intro z hz
  rw [he]
  apply neverZero18 (b := 1)
  intro v hv
  let r := fun i => star v ⬝ᵥ (A i) *ᵥ v
  have hn (i) : 0 ≤ (r i).re ∧ 0 = (r i).im :=
    Complex.nonneg_iff.mp ((ha i).dotProduct_mulVec_nonneg v)
  have hs : 0 < ∑ i, (r i).re := by
    have h0 : (1 : Mat d).PosDef := Matrix.PosDef.one
    have h := (Complex.pos_iff.mp (h0.dotProduct_mulVec_pos hv)).1
    rw [← hu, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at h
    exact h
  have hx : ∃ i ∈ Finset.univ, 0 < (r i).re := by
    by_contra! h
    exact (not_le.mpr hs) (Finset.sum_nonpos h)
  rw [one_mul, Matrix.sum_mulVec, dotProduct_sum, Complex.im_sum]
  have hw (i) : (star v ⬝ᵥ (z i • A i) *ᵥ v).im = (z i).im * (r i).re := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_im]
    change (z i).re * (r i).im + _ = _
    rw [← (hn i).2, mul_zero, zero_add]
  simp only [hw]
  obtain ⟨j, hj, hp⟩ := hx
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hz i).le (hn i).1)
    ⟨j, hj, mul_pos (hz j) hp⟩

lemma mssEps {d m : ℕ} (A : Fin m → Mat d) (hu : ∑ i, A i = 1)
    (hd : 0 < d) {ε : ℝ} (hte : ∀ i, trace (A i) ≤ (ε : ℂ)) : 0 < ε := by
  by_contra! h
  have ht : (∑ i, (A i).trace.re) ≤ 0 := by
    apply Finset.sum_nonpos
    exact fun i _ => (hte i).1.trans h
  rw [← Complex.re_sum, ← Matrix.trace_sum, hu, Matrix.trace_one, Fintype.card_fin,
    Complex.natCast_re] at ht
  exact (not_le.mpr (Nat.cast_pos.mpr hd : (0 : ℝ) < d)) ht

lemma mssAbove {d m : ℕ} (A : Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef)
    (hu : ∑ i, A i = 1) (p : Multi m)
    (he : ∀ z : Vec m, MvPolynomial.eval₂ Complex.ofRealHom z p = (∑ i, z i • A i).det)
    {t : ℝ} (ht : 0 < t) : isAbove p (fun _ => t) := by
  intro u h
  have hsum (s : Finset (Fin m)) : (∑ i ∈ s, (u i : ℂ) • A i).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
    | @insert a s hne ih =>
      rw [Finset.sum_insert hne]
      exact ((ha a).smul (Complex.nonneg_iff.mpr ⟨h a, rfl⟩ : 0 ≤ (u a : ℂ))).add ih
  have hi : (1 : Mat d).PosDef := Matrix.PosDef.one
  have hp := (hi.smul (Complex.pos_iff.mpr ⟨ht, rfl⟩ : 0 < (t : ℂ))).add_posSemidef (hsum Finset.univ)
  have hx : 0 < (valR p ((fun _ => t) + u) : ℂ) := by
    unfold valR
    rw [← evalReal35, he]
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum, hu]
    exact hp.det_pos
  exact (Complex.pos_iff.mp hx).1

lemma mssBound {d m : ℕ} (A : Fin m → Mat d) (hu : ∑ i, A i = 1)
    (p : Multi m)
    (he : ∀ z : Vec m, MvPolynomial.eval₂ Complex.ofRealHom z p = (∑ i, z i • A i).det)
    {ε : ℝ} (hε : 0 < ε) (hte : ∀ i, trace (A i) ≤ (ε : ℂ)) (i : Fin m) :
    barrier p i (fun _ => Real.sqrt ε + ε) ≤ 1 - 1 / (1 + Real.sqrt ε) := by
  let t := Real.sqrt ε + ε
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < 1 + Real.sqrt ε := by positivity
  have h := (eq_div_iff (Complex.ofReal_ne_zero.mpr ht.ne')).mp (mssTrace A hu p he t ht i)
  have h' := congrArg Complex.re h
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h'
  calc
    _ ≤ ε / t := (le_div_iff₀ ht).mpr (h'.trans_le (hte i).1)
    _ = _ := by
      field_simp
      unfold t
      nlinarith [Real.sq_sqrt hε.le]

lemma mssLargest {d : ℕ} (hd : 0 < d) {f : CR} {a : Fin d → ℝ}
    (hf : factored f a) : ∃ r, maxroot f r := by
  cases d with
  | zero => omega
  | succ n => exact ⟨_, atLast hf⟩

/- [REPAIR] The frozen formulation requires d > 0 to express existence of a
   largest root. In dimension zero the determinant is the constant one and
   there is no largest root. No sign assumption on ε is added: mssEps proves
   positivity from the trace and sum hypotheses in every allowed dimension. -/
theorem ibPrevious20 : Audit.A2580.claim_20 := by
  intro d m A ε hd ha hu hte
  have hε := mssEps A hu hd hte
  let t := Real.sqrt ε + ε
  let δ := 1 + Real.sqrt ε
  have ht : 0 < t := by unfold t; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p, he⟩ := mssPencil A ha hu
  obtain ⟨q, hq, hdiag⟩ := mssInduct ibPrevious25 ibPrevious26 p (fun _ => t) δ hδ
    (mssStable A ha hu p he) (mssAbove A ha hu p he ht) (mssBound A hu p he hε hte)
  have hv : (fun w => MvPolynomial.eval₂ Complex.ofRealHom w p) =
      (fun w : Vec m => (∑ i, w i • A i).det) := funext he
  rw [hv] at hdiag
  obtain ⟨a, hf⟩ := Audit.A2580.prove_claim_18 d m A ha
  obtain ⟨r, hr⟩ := mssLargest hd hf
  refine ⟨r, hr, ?_⟩
  have had : t + δ = (1 + Real.sqrt ε)^2 := by
    unfold t δ
    nlinarith [Real.sq_sqrt hε.le]
  rw [← had]
  by_contra! h
  have hu' := hq (fun _ => r - (t + δ)) (fun _ => sub_nonneg.mpr h.le)
  have heq : (fun _ : Fin m => t + δ) + (fun _ => r - (t + δ)) = (fun _ => r) := by
    funext i
    rw [Pi.add_apply]
    ring
  rw [heq] at hu'
  have hzero := hr.1
  rw [Audit.A2580.prove_claim_21 d m A ha hu, ← hdiag, evalReal35 q (fun _ => r)] at hzero
  exact hu'.ne' (Complex.ofReal_eq_zero.mp hzero)

open Audit.A2580

noncomputable def iaAngle (x t u : ℝ) := Real.pi / 2 + Real.arctan ((u-x)*t)

noncomputable def iaSum {n : ℕ} (a : Fin n → ℝ) (x t : ℝ) :=
  ∑ i, iaAngle x t (a i)

noncomputable def iaPoint (x t : ℝ) : ℂ := (x : ℂ) + (1 / (t : ℂ)) * Complex.I

open Filter Topology

lemma iaRHigh {x u : ℝ} (h : x < u) :
    Tendsto (fun t : ℝ => iaAngle x t u) atTop (𝓝 Real.pi) := by
  have h1 : Tendsto (fun t : ℝ => (u-x)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr h)
  have h2 : Tendsto (fun t : ℝ => Real.arctan ((u-x)*t)) atTop (𝓝 (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  simpa only [iaAngle, add_halves] using h2.const_add (Real.pi/2)

lemma iaRLow {x u : ℝ} (h : u < x) :
    Tendsto (fun t : ℝ => Real.pi - iaAngle x t u) atTop (𝓝 Real.pi) := by
  have e (t : ℝ) : Real.pi - iaAngle x t u = iaAngle u t x := by
    unfold iaAngle
    rw [show (u-x)*t = -((x-u)*t) by ring, Real.arctan_neg]
    ring
  simp_rw [e]
  exact iaRHigh h

/- Among the two indexed sums, keep only the large angles of the first
   and the large complementary angles of the second. There are n+3 of
   these terms, each tending to π, even if other roots equal x. -/
lemma iaRBound {n : ℕ} (a b : Fin (n+1) → ℝ) (ha : Monotone a) (hb : Monotone b)
    (j : Fin n) (x : ℝ) (hx : b j.succ < x) (hy : x < a j.castSucc) :
    ∃ T : ℝ, 0 < T ∧ Real.pi < iaSum a x T - iaSum b x T := by
  let U := Finset.Ici j.castSucc
  let L := Finset.Iic j.succ
  have hc : U.card + L.card = n + 3 := by
    simp only [U,L,Fin.card_Ici,Fin.card_Iic,Fin.val_castSucc,Fin.val_succ]
    omega
  have hu : Tendsto (fun t : ℝ => ∑ i ∈ U, iaAngle x t (a i)) atTop
      (𝓝 (∑ _i ∈ U, Real.pi)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    exact iaRHigh (hy.trans_le (ha (Finset.mem_Ici.mp hi)))
  have hl : Tendsto (fun t : ℝ => ∑ i ∈ L, (Real.pi - iaAngle x t (b i))) atTop
      (𝓝 (∑ _i ∈ L, Real.pi)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    exact iaRLow ((hb (Finset.mem_Iic.mp hi)).trans_lt hx)
  have eq : (∑ _i ∈ U, Real.pi) + (∑ _i ∈ L, Real.pi) =
      ((n : ℝ)+3)*Real.pi := by
    rw [Finset.sum_const, Finset.sum_const, ← add_smul, hc, nsmul_eq_mul]
    push_cast
    rfl
  have both := hu.add hl
  rw [eq] at both
  have lt : ((n:ℝ)+2)*Real.pi < ((n:ℝ)+3)*Real.pi := by linarith [Real.pi_pos]
  obtain ⟨T,hT,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (both.eventually (lt_mem_nhds lt))).exists
  refine ⟨T,hT,?_⟩
  have ea : (∑ i ∈ U, iaAngle x T (a i)) ≤ iaSum a x T := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    unfold iaAngle
    linarith [Real.neg_pi_div_two_lt_arctan ((a i-x)*T)]
  have eb : (∑ i ∈ L, (Real.pi - iaAngle x T (b i))) ≤
      ∑ i, (Real.pi - iaAngle x T (b i)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    unfold iaAngle
    linarith [Real.arctan_lt_pi_div_two ((b i-x)*T)]
  conv_rhs at eb =>
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  change (∑ i ∈ L, (Real.pi - iaAngle x T (b i))) ≤
    ((n:ℝ)+1)*Real.pi - iaSum b x T at eb
  linarith

lemma iaReach {n : ℕ} (a b : Fin (n+1) → ℝ) (ha : Monotone a) (hb : Monotone b)
    (j : Fin n) (h : b j.succ < a j.castSucc) :
    ∃ x t : ℝ, 0 < t ∧ iaSum a x t - iaSum b x t = Real.pi := by
  obtain ⟨x,hx,hy⟩ := exists_between h
  obtain ⟨T,hT,hbig⟩ := iaRBound a b ha hb j x hx hy
  let s := fun t : ℝ => iaSum a x t - iaSum b x t
  have hzero : s 0 = 0 := by simp [s,iaSum,iaAngle]
  have cont : Continuous s := by
    unfold s iaSum iaAngle
    fun_prop
  have contains : Real.pi ∈ Set.Icc (s 0) (s T) := ⟨by rw [hzero]; exact Real.pi_pos.le,hbig.le⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hT.le cont.continuousOn contains
  refine ⟨x,t,lt_of_le_of_ne ht.1 ?_,eq⟩
  intro e
  exact Real.pi_pos.ne (hzero.symm.trans (e.symm ▸ eq))

lemma iaPFactor (x t u : ℝ) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ iaPoint x t - u =
      (r : ℂ) * Complex.exp ((iaAngle x t u : ℂ) * Complex.I) := by
  have hs : 0 < Real.sqrt (1 + ((u-x)*t)^2) := by positivity
  refine ⟨Real.sqrt (1 + ((u-x)*t)^2) / t, div_pos hs ht, ?_⟩
  have hpt : iaPoint x t = (x : ℂ) + ((1/t : ℝ) : ℂ) * Complex.I := by
    simp [iaPoint]
  rw [hpt]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, mul_zero, sub_zero, add_zero,
      iaAngle, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      one_mul, Real.sin_arctan]
    field_simp
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, mul_one, sub_zero, add_zero, zero_add,
      iaAngle, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      one_mul, Real.cos_arctan]
    field_simp

lemma iaPolar {n : ℕ} {f : CR} {a : Fin n → ℝ} (hf : factored f a)
    (x t : ℝ) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ f (iaPoint x t) =
      (ρ : ℂ) * Complex.exp ((iaSum a x t : ℂ) * Complex.I) := by
  obtain ⟨k, hk, he⟩ := hf.2
  choose r hr hr' using fun i => iaPFactor x t (a i) ht
  refine ⟨k * ∏ i, r i, mul_pos hk (Finset.prod_pos (fun i _ => hr i)), ?_⟩
  rw [he]
  simp_rw [hr']
  rw [Finset.prod_mul_distrib, iaSum, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, mul_assoc]

lemma iaPos {n : ℕ} {f : CR} {a : Fin n → ℝ} (hf : factored f a)
    (x t β : ℝ) (ht : 0 < t) (h1 : β < iaSum a x t)
    (h2 : iaSum a x t < β + Real.pi) :
    0 < (f (iaPoint x t) * Complex.exp (-(β : ℂ) * Complex.I)).im := by
  obtain ⟨ρ, hρ, he⟩ := iaPolar hf x t ht
  have hu : (iaSum a x t : ℂ) * Complex.I + -(β : ℂ) * Complex.I =
      ((iaSum a x t - β : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, mul_assoc, ← Complex.exp_add, hu]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by linarith))

open Audit.A2580

-- Normalize only after establishing the degree of the real polynomial.
open Polynomial in
lemma iaCFactor {d : ℕ} (p : Polynomial ℝ) (hd : p.natDegree = d)
    (hp : 0 < p.leadingCoeff)
    (hn : ∀ z : ℂ, 0 < z.im → p.eval₂ Complex.ofRealHom z ≠ 0) :
    ∃ a : Fin d → ℝ, factored (fun z => p.eval₂ Complex.ofRealHom z) a := by
  let q := p.map Complex.ofRealHom
  have hq : q.leadingCoeff = (p.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective p
  have hne : q.leadingCoeff ≠ 0 := by rw [hq]; exact_mod_cast hp.ne'
  let Q := q * Polynomial.C q.leadingCoeff⁻¹
  have hm : Q.Monic := Polynomial.monic_mul_leadingCoeff_inv (Polynomial.leadingCoeff_ne_zero.mp hne)
  have hdeg : Q.natDegree = d := by
    unfold Q
    rw [Polynomial.natDegree_mul_C (inv_ne_zero hne)]
    exact (Polynomial.natDegree_map Complex.ofRealHom).trans hd
  have he (z : ℂ) : Q.eval z = p.eval₂ Complex.ofRealHom z * q.leadingCoeff⁻¹ := by
    unfold Q
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact congrArg (· * q.leadingCoeff⁻¹) (Polynomial.eval_map Complex.ofRealHom z)
  have hconj (z : ℂ) : p.eval₂ Complex.ofRealHom (starRingEnd ℂ z) =
      starRingEnd ℂ (p.eval₂ Complex.ofRealHom z) := by
    simp only [Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow, Complex.ofRealHom_eq_coe,
      Complex.conj_ofReal]
  have hre (z : ℂ) (hz : Q.eval z = 0) : z.im = 0 := by
    rw [he] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_right (inv_ne_zero hne)
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact (hn (starRingEnd ℂ z) (by simpa using h) (by rw [hconj, hzero, map_zero])).elim
    · exact h
    · exact (hn z h hzero).elim
  obtain ⟨a, ha, k, hk, hfac⟩ := sortedRoots18 d Q hm hdeg hre
  refine ⟨a, ha, p.leadingCoeff * k, mul_pos hp hk, ?_⟩
  intro z
  have hz : Q.eval z = k * ∏ i, (z - a i) := hfac z
  rw [Complex.ofReal_mul, mul_assoc, ← hz, he, ← hq]
  field_simp

open Polynomial in
lemma iaCombo {n k : ℕ} (f : Fin k → Polynomial ℝ)
    (hf : ∀ i, (f i).natDegree = n+1 ∧ 0 < (f i).leadingCoeff)
    (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1)
    (hn : ∀ z : ℂ, 0 < z.im → (∑ i, (c i : ℂ) * (f i).eval₂ Complex.ofRealHom z) ≠ 0) :
    ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * (f i).eval₂ Complex.ofRealHom z) a := by
  let p := ∑ i, Polynomial.C (c i) * f i
  have hcoeff (i : Fin k) : 0 < (f i).coeff (n+1) := by
    rw [← (hf i).1, coeff_natDegree]
    exact (hf i).2
  have hpos : ∃ i, 0 < c i := by
    by_contra! h
    have he : ∑ i, c i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith
  obtain ⟨j, hj⟩ := hpos
  have htop : 0 < p.coeff (n+1) := by
    dsimp only [p]
    rw [finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (hcoeff i).le)
      ⟨j, Finset.mem_univ _, mul_pos hj (hcoeff j)⟩
  have hdeg : p.natDegree = n+1 := by
    exact le_antisymm (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      (natDegree_C_mul_le (c i) (f i)).trans (hf i).1.le)) (le_natDegree_of_ne_zero htop.ne')
  have hlead : 0 < p.leadingCoeff := by rwa [← coeff_natDegree, hdeg]
  have he (z : ℂ) : p.eval₂ Complex.ofRealHom z =
      ∑ i, (c i : ℂ) * (f i).eval₂ Complex.ofRealHom z := by
    simp only [p, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Complex.ofRealHom_eq_coe]
  have hr := iaCFactor p hdeg hlead (fun z hz => by rw [he]; exact hn z hz)
  simpa only [he] using hr

open Audit.A2580
open scoped ComplexOrder

lemma iaWPSD {d k : ℕ} (v : Fin k → Vec d) (p : Fin k → ℝ) (h : ∀ j, 0 ≤ p j) :
    (∑ j, (p j : ℂ) • outerM (v j)).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ =>
    (Matrix.posSemidef_vecMulVec_self_star (v j)).smul (Complex.zero_le_real.mpr (h j))

lemma iaWeight {n m : ℕ} {l : Fin m → ℕ}
    (v : (i : Fin m) → Fin (l i) → Vec (n+1))
    (p : (i : Fin m) → Fin (l i) → ℝ)
    (h : ∀ i j, 0 ≤ p i j) (hp : ∀ i, 0 < ∑ j, p i j) :
    ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ s : ChoiceAt l, leaf v p s z) a := by
  let w (i : Fin m) := ∑ j, p i j
  let q (i : Fin m) (j : Fin (l i)) := p i j / w i
  have hw (i : Fin m) : 0 < w i := hp i
  have hq (i : Fin m) : ∑ j, q i j = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self (hw i).ne'
  let A (i : Fin m) := ∑ j, (q i j : ℂ) • outerM (v i j)
  have ha (i : Fin m) : (A i).PosSemidef :=
    iaWPSD (v i) (q i) fun j => div_nonneg (h i j) (hw i).le
  obtain ⟨a, hm, c, hc, he⟩ := prove_claim_18 (n+1) m A ha
  refine ⟨a, hm, (∏ i, w i) * c, mul_pos (Finset.prod_pos (fun i _ => hw i)) hc, ?_⟩
  intro z
  have hqz : (∑ s : ChoiceAt l, leaf v q s z) = mixed A z :=
    iter16 l v q hq (z • (1 : Mat (n+1)))
  rw [Complex.ofReal_mul, mul_assoc, ← he z, ← hqz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold leaf
  rw [← mul_assoc, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (mul_div_cancel₀ (p i (s i)) (hw i).ne').symm

lemma iaWTrace {d k : ℕ} (v : Fin k → Vec d) (p : Fin k → ℝ) :
    Matrix.trace (∑ j, (p j : ℂ) • outerM (v j)) =
      ((∑ j, p j * ∑ i, Complex.normSq (v j i) : ℝ) : ℂ) := by
  rw [Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  simp [Matrix.trace, Matrix.diag, outerM, Matrix.vecMulVec, Complex.mul_conj]

open Audit.A2580

/- Fix the choices strictly before i, insert the mixture c at i, and
   leave the remaining coordinates unrestricted. Multiplication by p
   keeps the original probability of each surviving choice. -/
lemma iaPrefix {n m : ℕ} {l : Fin m → ℕ}
    (v : (i : Fin m) → Fin (l i) → Vec (n+1))
    (p : (i : Fin m) → Fin (l i) → ℝ) (hp : weights p) (s : ChoiceAt l)
    (i : Fin m) (c : Fin (l i) → ℝ) (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1) :
    ∃ q : (k : Fin m) → Fin (l k) → ℝ, (∀ k j, 0 ≤ q k j) ∧
      (∀ k, 0 < ∑ j, q k j) ∧ ∀ z : ℂ,
      (∑ j : Fin (l i), (c j : ℂ) * ∑ t : ChoiceAt l,
        if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then leaf v p t z else 0) =
      ∑ t : ChoiceAt l, leaf v q t z := by
  let u (k : Fin m) (j : Fin (l k)) : ℝ := if k < i ∧ j ≠ s k then 0 else 1
  let w : (k : Fin m) → Fin (l k) → ℝ := Function.update u i c
  let q (k : Fin m) (j : Fin (l k)) := w k j * p k j
  have wi : w i = c := Function.update_self i c u
  have wk (k : Fin m) (h : k ≠ i) : w k = u k := Function.update_of_ne h _ _
  have hq (k : Fin m) (j : Fin (l k)) : 0 ≤ q k j := by
    apply mul_nonneg _ (hp.1 k j).le
    by_cases h : k = i
    · subst k
      rw [wi]
      exact hc j
    · rw [wk k h]
      unfold u
      split <;> norm_num
  refine ⟨q,hq,?_,?_⟩
  · intro k
    apply Finset.sum_pos' (fun j _ => hq k j)
    by_cases e : k = i
    · subst k
      have pos : 0 < ∑ j, c j := hs.symm ▸ zero_lt_one
      obtain ⟨j,hj,hc'⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hc j)).mp pos
      refine ⟨j,hj,?_⟩
      unfold q
      rw [wi]
      exact mul_pos hc' (hp.1 i j)
    · exact ⟨s k,Finset.mem_univ _,by simpa [q,wk k e,u] using hp.1 k (s k)⟩
  · intro z
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single_of_mem (t i) (Finset.mem_univ _)]
    · have prod : (∏ k, (w k (t k) : ℂ)) =
          if ∀ k : Fin m, k < i → t k = s k then (c (t i) : ℂ) else 0 := by
        split
        · next h =>
          rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _),wi]
          intro k _ hki
          rw [wk k hki]
          have hh : ¬(k < i ∧ t k ≠ s k) := fun a => a.2 (h k a.1)
          simp [u,hh]
        · next h =>
          push Not at h
          obtain ⟨k,hk,hne⟩ := h
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          rw [wk k hk.ne]
          simp [u,hk,hne]
      simp only [and_true,leaf,q,Complex.ofReal_mul,Finset.prod_mul_distrib,prod]
      split <;> simp [mul_assoc]
    · intro j _ hji
      simp [Ne.symm hji]

open Audit.A2580 Matrix
open scoped ComplexOrder

lemma iaNDot {d : ℕ} (x : Vec d) :
    ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) = star x ⬝ᵥ x := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj]

lemma iaNUnit {d : ℕ} (U : unitary (Mat d)) (x : Vec d) :
    (∑ i, Complex.normSq (((U : Mat d) *ᵥ x) i)) = ∑ i, Complex.normSq (x i) := by
  apply Complex.ofReal_injective
  rw [iaNDot, iaNDot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hU : (U : Mat d)ᴴ * (U : Mat d) = 1 := U.property.1
  rw [hU, one_mulVec]

lemma iaNRoot {d : ℕ} {A : Mat d} (h : A.IsHermitian) (i : Fin d) :
    charF A (h.eigenvalues i) = 0 := by
  have hs : (h.eigenvalues i : ℂ) • (1 : Mat d) = Matrix.scalar _ (h.eigenvalues i : ℂ) := by
    ext k j
    by_cases e : k = j <;> simp [e, Matrix.scalar_apply]
  rw [charF, hs, ← Matrix.eval_charpoly, h.charpoly_eq, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma iaNorm {d : ℕ} (A : Mat d) (ha : A.PosSemidef) {r : ℝ}
    (hr : ∀ s : ℝ, charF A s = 0 → s ≤ r) (hp : 0 ≤ r) : opBound A r := by
  intro x hx
  let U := ha.1.eigenvectorUnitary
  let y : Vec d := (star U : Mat d) *ᵥ x
  let D : Mat d := Matrix.diagonal fun i => (ha.1.eigenvalues i : ℂ)
  have hy : (∑ i, Complex.normSq (y i)) = 1 := (iaNUnit (star U) x).trans hx
  have he : A *ᵥ x = (U : Mat d) *ᵥ (D *ᵥ y) := by
    conv_lhs => rw [ha.1.spectral_theorem, Unitary.conjStarAlgAut_apply,
      ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  apply (Real.sqrt_le_iff).2
  refine ⟨hp, ?_⟩
  rw [he, iaNUnit]
  calc
    _ ≤ ∑ i, r^2 * Complex.normSq (y i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show (D *ᵥ y) i = (ha.1.eigenvalues i : ℂ) * y i from mulVec_diagonal _ _ _,
        Complex.normSq_mul, Complex.normSq_ofReal, sq]
      exact mul_le_mul_of_nonneg_right
        (mul_self_le_mul_self (ha.eigenvalues_nonneg i) (hr _ (iaNRoot ha.1 i)))
        (Complex.normSq_nonneg _)
    _ = r^2 := by rw [← Finset.mul_sum, hy, mul_one]

lemma iaBetween {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (h : ∀ j, a j.castSucc ≤ b j ∧ b j ≤ a j.succ) (x t : ℝ) (ht : 0 < t) :
    iaSum b x t < iaSum a x t ∧ iaSum a x t < iaSum b x t + Real.pi := by
  have mono : Monotone (iaAngle x t) := by
    intro v w he
    exact add_le_add_right (Real.arctan_strictMono.monotone
      (mul_le_mul_of_nonneg_right (sub_le_sub he le_rfl) ht.le)) _
  unfold iaSum
  constructor
  · rw [Fin.sum_univ_succ]
    have hp : 0 < iaAngle x t (a 0) := by
      unfold iaAngle
      linarith [Real.neg_pi_div_two_lt_arctan ((a 0 - x)*t)]
    exact lt_add_of_pos_of_le hp (Finset.sum_le_sum fun i _ => mono (h i).2)
  · rw [Fin.sum_univ_castSucc]
    apply add_lt_add_of_le_of_lt (Finset.sum_le_sum fun i _ => mono (h i).1)
    unfold iaAngle
    linarith [Real.arctan_lt_pi_div_two ((a (Fin.last n) - x)*t)]

lemma iaForwardNZ {n k : ℕ} {f : Fin k → CR} (h : common n f)
    (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) :
    ∀ z : ℂ, 0 < z.im → (∑ i, (c i : ℂ) * f i z) ≠ 0 := by
  intro z hz hzero
  obtain ⟨b, _, hf⟩ := h
  let t := 1 / z.im
  have ht : 0 < t := one_div_pos.mpr hz
  have he : iaPoint z.re t = z := by
    unfold iaPoint t
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, one_div_one_div]
    exact Complex.re_add_im z
  let β := iaSum b z.re t
  let w := Complex.exp (-(β : ℂ) * Complex.I)
  have hpos (i) : 0 < (f i z * w).im := by
    obtain ⟨a, ha, hab⟩ := hf i
    obtain ⟨h1,h2⟩ := iaBetween a b hab z.re t ht
    have hp := iaPos ha z.re t β ht h1 h2
    rw [he] at hp
    exact hp
  obtain ⟨j,hj,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hlt : 0 < ∑ i, c i * (f i z * w).im :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (hpos i).le)
      ⟨j,hj,mul_pos (lt_of_le_of_ne (hc j) (Ne.symm hn)) (hpos j)⟩
  have hh := congrArg (fun v : ℂ => (v * w).im) hzero
  have mult (a : ℝ) (v : ℂ) : ((a : ℂ) * v).im = a * v.im := by simp [Complex.mul_im]
  simp only [Finset.sum_mul, Complex.im_sum, mul_assoc, mult,
    zero_mul, Complex.zero_im] at hh
  exact hlt.ne' hh

lemma iaNoZero {n k : ℕ} (f : Fin k → CR)
    (H : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
      ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * f i z) a)
    (i j : Fin k) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (z : ℂ) (hz : 0 < z.im) : (s : ℂ)*f i z + (t : ℂ)*f j z ≠ 0 := by
  let c := fun l : Fin k => ((if l = i then s else 0) + (if l = j then t else 0)) / (s+t)
  have hc : ∀ l, 0 ≤ c l := by
    intro l
    unfold c
    split_ifs <;> positivity
  have hst : 0 < s+t := by positivity
  have h1 : ∑ l, c l = 1 := by
    simp [c, ← Finset.sum_div, Finset.sum_add_distrib, div_self hst.ne']
  obtain ⟨a, _, K, hK, he⟩ := H c hc h1
  have hne : (∑ l, (c l : ℂ) * f l z) ≠ 0 := by
    dsimp only at he
    rw [he]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hK.ne') (Finset.prod_ne_zero_iff.mpr ?_)
    intro l _
    exact sub_ne_zero.mpr (fun e => hz.ne' (by rw [e, Complex.ofReal_im]))
  intro h
  apply hne
  simp only [c, Complex.ofReal_div, Complex.ofReal_add, apply_ite Complex.ofReal,
    Complex.ofReal_zero, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib]
  simp [h]

lemma iaOppose {n k : ℕ} (f : Fin k → CR)
    (H : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
      ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * f i z) a)
    (a : Fin k → Fin (n+1) → ℝ) (ha : ∀ i, factored (f i) (a i))
    (i j : Fin k) (l : Fin n) : a i l.castSucc ≤ a j l.succ := by
  by_contra! h
  obtain ⟨x,t,ht,hπ⟩ := iaReach (a i) (a j) (ha i).1 (ha j).1 l h
  obtain ⟨u,hu,heu⟩ := iaPolar (ha i) x t ht
  obtain ⟨v,hv,hev⟩ := iaPolar (ha j) x t ht
  have hz : 0 < (iaPoint x t).im := by simp [iaPoint, ← Complex.ofReal_inv, ht]
  apply iaNoZero f H i j v u hv hu _ hz
  rw [heu, hev, sub_eq_iff_eq_add.mp hπ, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

lemma iaReverse {n k : ℕ} (f : Fin k → CR) (hk : 0 < k)
    (H : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
      ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * f i z) a) :
    common n f := by
  have hf (i : Fin k) : ∃ a : Fin (n+1) → ℝ, factored (f i) a := by
    have h := H (fun j => if j = i then 1 else 0)
      (fun j => by split <;> simp) (by simp)
    simpa [apply_ite Complex.ofReal, ite_mul] using h
  choose a ha using hf
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, Finset.mem_univ _⟩
  let b := fun l : Fin n => Finset.univ.sup' hne (fun i => a i l.castSucc)
  refine ⟨b, ?_, fun i => ⟨a i, ha i, fun l => ⟨?_, ?_⟩⟩⟩
  · intro l j h
    exact Finset.sup'_le hne _ (fun i _ => ((ha i).1 (Fin.castSucc_le_castSucc_iff.mpr h)).trans
      (Finset.le_sup' (fun i => a i j.castSucc) (Finset.mem_univ i)))
  · exact Finset.le_sup' (fun j => a j l.castSucc) (Finset.mem_univ i)
  · exact Finset.sup'_le hne _ (fun j _ => iaOppose f H a ha j i l)

theorem prove_claim_12 : Audit.A2580.claim_12 := by
  intro n k f hk hf
  constructor
  · intro h c hc hs
    exact iaCombo f hf c hc hs (iaForwardNZ h c hc hs)
  · exact iaReverse _ hk

lemma iaLeaf {n m : ℕ} {l : Fin m → ℕ} (v : (i : Fin m) → Fin (l i) → Vec (n+1))
    (p : (i : Fin m) → Fin (l i) → ℝ) (hp : weights p) (s : ChoiceAt l) :
    ∃ a : Fin (n+1) → ℝ, factored (leaf v p s) a := by
  let q := fun i (j : Fin (l i)) => if j = s i then p i j else 0
  have hq (i j) : 0 ≤ q i j := by
    unfold q
    split
    · exact (hp.1 i j).le
    · exact le_rfl
  have hsum (i) : 0 < ∑ j, q i j := by simpa [q] using hp.1 i (s i)
  have hf := iaWeight v q hq hsum
  have he : (fun z => ∑ t : ChoiceAt l, leaf v q t z) = leaf v p s := by
    funext z
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
    · simp [leaf, q]
    · intro t _ hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      unfold leaf
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
      simp [q, hi]
  rwa [he] at hf

lemma iaFamily {n m : ℕ} {l : Fin m → ℕ} (v : (i : Fin m) → Fin (l i) → Vec (n+1))
    (p : (i : Fin m) → Fin (l i) → ℝ) (hp : weights p) : family n l (leaf v p) := by
  refine ⟨iaLeaf v p hp, ?_⟩
  intro s i
  apply iaReverse _ (Nat.zero_lt_of_lt (s i).isLt)
  intro c hc hs
  obtain ⟨q, hq, hpq, he⟩ := iaPrefix v p hp s i c hc hs
  rw [funext he]
  exact iaWeight v q hq hpq

/- The indexed proof permits coincident vectors at distinct indices.
   In particular it covers every listing of support points without repetition. -/
theorem prove_claim_19 : Audit.A2580.claim_19 := by
  intro n m l v p hp _
  exact iaFamily v p hp

lemma iaPick (h20 : Audit.A2580.claim_20) {n m : ℕ} {l : Fin m → ℕ}
    (v : (i : Fin m) → Fin (l i) → Vec (n+1)) (p : (i : Fin m) → Fin (l i) → ℝ)
    (hp : weights p) {ε : ℝ}
    (hu : (∑ i, ∑ j, (p i j : ℂ) • outerM (v i j)) = 1)
    (he : ∀ i, (∑ j, p i j * ∑ k, Complex.normSq (v i j k)) ≤ ε) :
    ∃ s : ChoiceAt l, ∀ t : ℝ, charF (∑ i, outerM (v i (s i))) t = 0 →
      t ≤ (1 + Real.sqrt ε)^2 := by
  have hn (i) : 0 < l i := by
    by_contra! hz
    have h := hp.2 i
    have : IsEmpty (Fin (l i)) := ⟨fun j => (not_lt.mpr (Nat.zero_le _)) (j.isLt.trans_le hz)⟩
    simp at h
  obtain ⟨s, x, y, ⟨_, hx⟩, ⟨hy, _⟩, hxy⟩ :=
    Audit.A2580.prove_claim_11 n m l (leaf v p) hn (iaFamily v p hp)
  let A := fun i => ∑ j, (p i j : ℂ) • outerM (v i j)
  have ha (i) : (A i).PosSemidef := iaWPSD (v i) (p i) fun j => (hp.1 i j).le
  have ht (i) : Matrix.trace (A i) ≤ (ε : ℂ) := by
    unfold A
    rw [iaWTrace]
    exact ⟨he i, rfl⟩
  obtain ⟨r, ⟨_,hr⟩, hb⟩ := h20 (n+1) m A ε (Nat.succ_pos _) ha hu ht
  have hyr : y ≤ r := by
    apply hr
    exact (Audit.A2580.prove_claim_16 _ _ l v p hp y).symm.trans hy
  refine ⟨s, fun t h => le_trans (hx t ?_) (hxy.trans (hyr.trans hb))⟩
  unfold leaf
  rw [h, mul_zero]

lemma ibSelection (h20 : Audit.A2580.claim_20) : Audit.A2580.claim_6 := by
  intro d m ε l v p hd _ _ hp hs hu he
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨s,hr⟩ := iaPick h20 v p ⟨hp,hs⟩ hu he
    refine ⟨s, iaNorm _ ?_ hr (sq_nonneg _)⟩
    exact Matrix.posSemidef_sum _ fun i _ =>
      Matrix.posSemidef_vecMulVec_self_star (v i (s i))

open Audit.A2580 Matrix
open scoped ComplexOrder

noncomputable def ibVec {d r : ℕ} (j : Fin r) (x : Vec d) : Vec (r*d) :=
  fun i => if (finProdFinEquiv.symm i).1 = j then x (finProdFinEquiv.symm i).2 else 0

noncomputable def ibLift {d r : ℕ} (j : Fin r) (x : Vec d) : Vec (r*d) :=
  (Real.sqrt r : ℂ) • ibVec j x

lemma ibMScale {d r : ℕ} (j : Fin r) (x : Vec d) :
    outerM (ibLift j x) = (r:ℂ) • outerM (ibVec j x) := by
  have h : (Real.sqrt r : ℂ)^2 = r := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg r)
  ext a b
  simp only [outerM, Matrix.vecMulVec_apply, Pi.star_apply, ibLift, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← h]
  ring

lemma ibMean {d m r : ℕ} (u : Fin m → Vec d) (hr : 0 < r)
    (hu : ∑ i, outerM (u i) = 1) :
    (∑ i, ∑ j : Fin r, (((1 / (r : ℝ) : ℝ) : ℂ)) • outerM (ibLift j (u i))) = 1 := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht : ((1 / (r : ℝ) : ℝ) : ℂ) * (r:ℂ) = 1 := by simp [hn]
  simp only [ibMScale, smul_smul, ht, one_smul]
  ext a b
  obtain ⟨⟨k,x⟩,rfl⟩ := (finProdFinEquiv (m := r) (n := d)).surjective a
  obtain ⟨⟨l,y⟩,rfl⟩ := (finProdFinEquiv (m := r) (n := d)).surjective b
  have h := congrArg (fun A : Mat d => A x y) hu
  simp only [Matrix.sum_apply,outerM,Matrix.vecMulVec_apply,Pi.star_apply] at h ⊢
  simp only [ibVec, Equiv.symm_apply_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases e : k = l
  · subst l
    simpa [ite_mul, Matrix.one_apply] using h
  · simp [ite_mul,e,Ne.symm e]

lemma ibLength {d r : ℕ} (j : Fin r) (x : Vec d) :
    (∑ i, Complex.normSq (ibLift j x i)) = (r:ℝ) * ∑ i, Complex.normSq (x i) := by
  rw [← (finProdFinEquiv (m := r) (n := d)).sum_comp
      (fun i => Complex.normSq (ibLift j x i)), Fintype.sum_prod_type]
  simp only [ibLift, Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (Nat.cast_nonneg r), ibVec, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [Finset.mul_sum]
  · intro k _ h
    simp [h]

lemma ibCLength {d r : ℕ} (j : Fin r) (x : Vec d) :
    (∑ i, Complex.normSq (ibVec j x i)) = ∑ i, Complex.normSq (x i) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin r × Fin d ≃ Fin (r*d)), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [ibVec]
  · intro k _ hk
    simp [ibVec, hk]

lemma ibCOne {d r : ℕ} (u x : Vec d) (a j : Fin r) :
    (outerM (ibLift a u)).mulVec (ibVec j x) =
      if a = j then (r : ℂ) • ibVec j ((outerM u).mulVec x) else 0 := by
  have hop (c y : ℂ) : MulOpposite.op c • y = y * c := rfl
  funext k
  simp only [outerM, Matrix.vecMulVec_mulVec, Pi.smul_apply, hop]
  have hdot : star (ibLift a u) ⬝ᵥ ibVec j x =
      if a = j then (Real.sqrt r : ℂ) * (star u ⬝ᵥ x) else 0 := by
    rw [dotProduct, ← Equiv.sum_comp (finProdFinEquiv : Fin r × Fin d ≃ Fin (r*d)),
      Fintype.sum_prod_type, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · by_cases e : a = j
      · subst a
        simp [ibLift, ibVec, dotProduct, Finset.mul_sum, mul_assoc]
      · simp [ibLift, ibVec, e, Ne.symm e]
    · intro l _ hl
      simp [ibVec, hl]
  rw [hdot]
  by_cases e : a = j
  · subst a
    have hs : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = r := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
    simp only [ite_true, ibLift, Pi.smul_apply, smul_eq_mul]
    by_cases h : (finProdFinEquiv.symm k).1 = j
    · simp only [ibVec, h, ite_true, Pi.smul_apply, hop]
      rw [mul_mul_mul_comm, hs]
    · simp only [ibVec, ite_eq_right h, mul_zero, zero_mul]
  · simp [e]

lemma ibCAction {d m r : ℕ} (u : Fin m → Vec d) (c : Fin m → Fin r) (j : Fin r) (x : Vec d) :
    (∑ i, outerM (ibLift (c i) (u i))).mulVec (ibVec j x) =
      (r : ℂ) • ibVec j ((∑ i with c i = j, outerM (u i)).mulVec x) := by
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  simp_rw [ibCOne]
  rw [← Finset.sum_filter, ← Finset.smul_sum]
  congr 1
  funext k
  simp only [ibVec, Finset.sum_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]

lemma ibCompress {d m r : ℕ} (u : Fin m → Vec d) (c : Fin m → Fin r)
    (hr : 0 < r) (b : ℝ) (hb : opBound (∑ i, outerM (ibLift (c i) (u i))) b)
    (j : Fin r) : opBound (∑ i with c i = j, outerM (u i)) (b / r) := by
  intro x hx
  have h := hb (ibVec j x) ((ibCLength j x).trans hx)
  rw [ibCAction] at h
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_natCast] at h
  rw [← Finset.mul_sum, ibCLength, ← pow_two, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _), mul_comm] at h
  exact (le_div_iff₀ (by exact_mod_cast hr : 0 < (r : ℝ))).mpr h

lemma ibNormSquare {r : ℕ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    (1 + Real.sqrt (r * δ))^2 / r = (1 / Real.sqrt r + Real.sqrt δ)^2 := by
  have hr' : (0:ℝ) < r := by positivity
  have hs : 0 < Real.sqrt r := by positivity
  rw [Real.sqrt_mul hr'.le, div_eq_iff hr'.ne']
  calc
    _ = ((1 / Real.sqrt r + Real.sqrt δ) * Real.sqrt r)^2 := by field_simp
    _ = _ := by rw [mul_pow, Real.sq_sqrt hr'.le]

lemma ibCorollary (h6 : Audit.A2580.claim_6) : Audit.A2580.claim_5 := by
  intro d m r δ u hd hm hr hu he
  have hδ : 0 < δ := by
    apply mssEps (fun i => outerM (u i)) hu hd
    intro i
    have eq : Matrix.trace (outerM (u i)) =
        ((∑ k, Complex.normSq (u i k) : ℝ) : ℂ) := by
      simp [Matrix.trace,Matrix.diag,outerM,Matrix.vecMulVec,Complex.mul_conj]
    rw [eq]
    exact ⟨he i, rfl⟩
  have hr' : (0 : ℝ) < r := by positivity
  let v := fun i (j : Fin r) => ibLift j (u i)
  let p := fun (_ : Fin m) (_ : Fin r) => 1 / (r:ℝ)
  have hs (i) : ∑ j, p i j = 1 := by simp [p, hr'.ne']
  have hn (i) : (∑ j, p i j * ∑ k, Complex.normSq (v i j k)) ≤ (r:ℝ) * δ := by
    simp only [v, ibLength, ← Finset.sum_mul, hs, one_mul]
    exact mul_le_mul_of_nonneg_left (he i) hr'.le
  obtain ⟨c,hc⟩ := h6 (r*d) m ((r:ℝ)*δ) (fun _ => r) v p (Nat.mul_pos hr hd) hm
    (mul_pos hr' hδ) (fun _ _ => one_div_pos.mpr hr') hs (ibMean u hr hu) hn
  refine ⟨c, fun j => ?_⟩
  rw [← ibNormSquare hr hδ]
  exact ibCompress u c hr _ hc j

open Audit.A2580 Matrix

lemma iwIFrame {d m : ℕ} (w : Fin m → Vec d) (x : Vec d) (s : Finset (Fin m)) :
    (frame w x s : ℂ) = star x ⬝ᵥ (∑ i ∈ s, outerM (w i)) *ᵥ x := by
  rw [frame, Complex.ofReal_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : outerM (w i) *ᵥ x = (star (w i) ⬝ᵥ x) • w i := by
    rw [outerM, Matrix.vecMulVec_mulVec]
    ext j
    simp [mul_comm]
  rw [he, dotProduct_smul, smul_eq_mul, star_dotProduct (w i) x,
    mul_comm, Complex.star_def, Complex.mul_conj]

lemma iwIExt {d : ℕ} {A B : Mat d}
    (h : ∀ x : Vec d, lengthV x = 1 → star x ⬝ᵥ A *ᵥ x = star x ⬝ᵥ B *ᵥ x) : A = B := by
  apply (Matrix.toLpLin 2 2).injective
  apply (ext_inner_map _ _).mp
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  let y := (‖x‖ : ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have hl : lengthV (WithLp.ofLp y) = 1 := by
    simpa only [lengthV, Complex.normSq_eq_norm_sq, EuclideanSpace.norm_eq] using hy
  have he : inner ℂ y (Matrix.toLpLin 2 2 A y) = inner ℂ y (Matrix.toLpLin 2 2 B y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, dotProduct_comm _ (star _)]
    exact h (WithLp.ofLp y) hl
  have he' := congrArg (star : ℂ → ℂ) he
  simp only [Complex.star_def, inner_conj_symm] at he'
  have hxy : x = (‖x‖ : ℂ) • y := (smul_inv_smul₀ hn x).symm
  rw [hxy]
  simp only [map_smul, inner_smul_left, inner_smul_right, he']

lemma iwISq {d : ℕ} (x : Vec d) (hx : lengthV x = 1) :
    (∑ i, Complex.normSq (x i)) = 1 := by
  have hu := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
    (f := fun i => Complex.normSq (x i)) fun i _ => Complex.normSq_nonneg _)
  rw [← hu]
  change lengthV x ^ 2 = 1
  rw [hx, one_pow]

lemma iwIdentity {d m : ℕ} (w : Fin m → Vec d)
    (ht : ∀ x : Vec d, lengthV x = 1 → frame w x Finset.univ = 16) :
    (∑ i, outerM (w i)) = (16 : ℂ) • (1 : Mat d) := by
  apply iwIExt
  intro x hx
  rw [← iwIFrame, ht x hx, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    ← iaNDot, iwISq x hx]
  norm_num

open Audit.A2580 Matrix

lemma iwBForm {d m : ℕ} (w : Fin m → Vec d) (S : Finset (Fin m)) (x : Vec d) :
    (frame w x S : ℂ) = star x ⬝ᵥ ((∑ i ∈ S, outerM (w i)) *ᵥ x) := by
  rw [frame, Complex.ofReal_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [outerM, dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct,
    smul_eq_mul, star_dotProduct (w i) x, Complex.star_def, Complex.mul_conj]

lemma iwBCauchy {d : ℕ} (x y : Vec d) :
    ‖star x ⬝ᵥ y‖ ≤ lengthV x * lengthV y := by
  unfold dotProduct
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, Pi.star_apply, norm_star]
  simpa only [Complex.sq_norm,lengthV] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)

lemma iwBound {d m : ℕ} (w : Fin m → Vec d) (S : Finset (Fin m)) (b : ℝ)
    (hb : opBound (∑ i ∈ S, outerM (w i)) b) (x : Vec d) (hx : lengthV x = 1) :
    frame w x S ≤ b := by
  have he : (∑ i, Complex.normSq (x i)) = 1 := by
    have h := Real.sq_sqrt (Finset.sum_nonneg
      (s := (Finset.univ : Finset (Fin d))) (fun i _ => Complex.normSq_nonneg (x i)))
    rw [← h, ← lengthV, hx, one_pow]
  have hp : 0 ≤ frame w x S := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hc := iwBCauchy x ((∑ i ∈ S, outerM (w i)) *ᵥ x)
  rw [← iwBForm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, hx, one_mul] at hc
  exact hc.trans (hb x he)

open Audit.A2580 Matrix
open scoped ComplexOrder

lemma iwWOuter {d : ℕ} (x : Vec d) :
    outerM ((4 : ℂ)⁻¹ • x) = (1/16 : ℂ) • outerM x := by
  ext i j
  simp [outerM, Matrix.vecMulVec_apply]
  ring

lemma iwWNorm {d : ℕ} (x : Vec d) (hx : lengthV x ≤ 1) :
    (∑ i, Complex.normSq (((4 : ℂ)⁻¹ • x) i)) ≤ 1/16 := by
  have hp : 0 ≤ ∑ i, Complex.normSq (x i) :=
    Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have he := Real.sq_sqrt hp
  unfold lengthV at hx
  have hs : ∑ i, Complex.normSq (x i) ≤ 1 := by
    simpa only [he, one_pow] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  have h4 : Complex.normSq (4 : ℂ)⁻¹ = 1/16 := by norm_num
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, h4, ← Finset.mul_sum]
  linarith

lemma iwWFrame {d m : ℕ} (w : Fin m → Vec d) (x : Vec d) (S : Finset (Fin m)) :
    frame (fun i => (4 : ℂ)⁻¹ • w i) x S = 1/16 * frame w x S := by
  have h4 : Complex.normSq (4 : ℂ)⁻¹ = 1/16 := by norm_num
  simp only [frame, dotProduct_smul, smul_eq_mul, Complex.normSq_mul, h4, Finset.mul_sum]

lemma iwWConstant : 16 * (1 / Real.sqrt 2 + Real.sqrt (1/16)) ^ 2 ≤ 15 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hq : Real.sqrt (1/16) = 1/4 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (1/16 : ℝ) by norm_num), Real.sqrt_nonneg (1/16)]
  have hi : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith
  rw [hi, hq]
  have hr : Real.sqrt 2 ≤ 3/2 := by nlinarith
  nlinarith

lemma iwWeaver (h5 : Audit.A2580.claim_5) : Audit.A2580.claim_8 := by
  refine ⟨16, 1, by norm_num, by norm_num, ?_⟩
  intro d m w hw ht
  by_cases hd : d = 0
  · subst d
    refine ⟨fun _ => 0, ?_⟩
    intro x hx
    simp [lengthV] at hx
  by_cases hm : m = 0
  · subst m
    refine ⟨fun _ => 0, ?_⟩
    intro x hx j
    norm_num [frame]
  let u := fun i => (4 : ℂ)⁻¹ • w i
  have hsum : (∑ i, outerM (u i)) = 1 := by
    simp only [u, iwWOuter, ← Finset.smul_sum, iwIdentity w ht, smul_smul]
    norm_num
  obtain ⟨c, hc⟩ := h5 d m 2 (1/16) u (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hm)
    (by norm_num) hsum (fun i => iwWNorm (w i) (hw i))
  refine ⟨c, ?_⟩
  intro x hx j
  have h := iwBound u (Finset.univ.filter fun i => c i = j) _ (hc j) x hx
  simp only [u, iwWFrame, Nat.cast_ofNat] at h
  linarith only [h, iwWConstant]

theorem prove_claim_6 : Audit.A2580.claim_6 := ibSelection ibPrevious20

theorem prove_claim_5 : Audit.A2580.claim_5 := ibCorollary prove_claim_6

theorem prove_claim_8 : Audit.A2580.claim_8 := iwWeaver prove_claim_5

end Sub.S11345
