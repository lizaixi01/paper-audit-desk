import Mathlib
import Audit.A2678

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11028

open Audit.A2678 Set Filter Topology
open scoped Classical
private theorem jmSPnorm (z w : ℂ) :
    ‖z - (starRingEnd ℂ) w‖ ^ 2 = ‖z - w‖ ^ 2 + 4 * z.im * w.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem jmSPden {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    z - (starRingEnd ℂ) w ≠ 0 := by
  intro he
  have him := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
  linarith

private theorem jmSPball {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖(z - w) / (z - (starRingEnd ℂ) w)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (jmSPden hz hw))]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [jmSPnorm]
  exact lt_add_of_pos_right _ (by positivity)

private theorem jmSPunit {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hu
  exact lt_irrefl _ hu

private theorem jmSPupper {w u : ℂ} (hw : 0 < w.im) (hu : ‖u‖ < 1) :
    0 < ((w - u * (starRingEnd ℂ) w) / (1 - u)).im := by
  have hsq : Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simpa using (sq_lt_sq₀ (norm_nonneg u) zero_le_one).mpr hu
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (jmSPunit hu))
  convert mul_pos hw (sub_pos.mpr hsq) using 1
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
    Complex.one_im, Complex.one_re, Complex.conj_im, Complex.conj_re, Complex.normSq_apply]
  ring

private theorem jmSPinverse {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    (w - (z - w) / (z - (starRingEnd ℂ) w) * (starRingEnd ℂ) w) /
      (1 - (z - w) / (z - (starRingEnd ℂ) w)) = z := by
  apply (div_eq_iff (jmSPunit (jmSPball hz hw))).mpr
  have h := jmSPden hz hw
  field_simp
  ring

theorem jmSchwarz (f : ℂ → ℂ)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (f z).im)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖f z - f w‖ ^ 2 * z.im * w.im ≤ ‖z - w‖ ^ 2 * (f z).im * (f w).im := by
  -- Conjugate f by Cayley maps centered at w and at f w.
  let g (u : ℂ) := (w - u * (starRingEnd ℂ) w) / (1 - u)
  let F (u : ℂ) := (f (g u) - f w) / (f (g u) - (starRingEnd ℂ) (f w))
  have hdF : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro u hu
    have hu' : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    have hgu : 0 < (g u).im := jmSPupper hw hu'
    have hgd : DifferentiableAt ℂ g u := by
      have hdu : DifferentiableAt ℂ (fun u : ℂ => u) u := differentiableAt_id
      exact ((differentiableAt_const w).sub (hdu.mul_const ((starRingEnd ℂ) w))).div
        ((differentiableAt_const (1 : ℂ)).sub hdu) (jmSPunit hu')
    have hfd : DifferentiableAt ℂ (fun u => f (g u)) u := (hd (g u) hgu).comp u hgd
    exact ((hfd.sub_const (f w)).div (hfd.sub_const ((starRingEnd ℂ) (f w)))
      (jmSPden (hi (g u) hgu) (hi w hw))).differentiableWithinAt
  have hmF : MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro u hu
    have hu' : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (jmSPball (hi (g u) (jmSPupper hw hu')) (hi w hw)).le
  have hzero : F 0 = 0 := by simp [F, g]
  have h := Complex.norm_le_norm_of_mapsTo_ball hdF hmF hzero (jmSPball hz hw)
  unfold F g at h
  rw [jmSPinverse hz hw, norm_div, norm_div] at h
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow, div_pow, div_le_div_iff₀
    (pow_pos (norm_pos_iff.mpr (jmSPden (hi z hz) (hi w hw))) 2)
    (pow_pos (norm_pos_iff.mpr (jmSPden hz hw)) 2),
    jmSPnorm z w, jmSPnorm (f z) (f w)] at hsq
  linarith only [hsq]

theorem jmRight (f g : ℝ → ℝ)
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 < g x)
    (hsp : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (f y - f x)^2 ≤ (y-x)^2 * g x * g y)
    (hinc : StrictMonoOn f (Ici 0)) (x y : ℝ) (hx : 0 ≤ x) (hy : x < y) :
    f y - f x ≤ g x * (y - x) := by
  have hf (t : ℝ) (ht : x < t) : 0 < f t - f x :=
    sub_pos.mpr (hinc hx (hx.trans ht.le) ht)
  let H (t : ℝ) := (t - x)⁻¹ - g x * (f t - f x)⁻¹
  let H' (t : ℝ) := -1 / (t - x)^2 - g x * (-g t / (f t - f x)^2)
  have hH (t : ℝ) (ht : x < t) : HasDerivAt H (H' t) t :=
    (((hasDerivAt_id' t).sub_const x).fun_inv (sub_pos.mpr ht).ne').fun_sub
      ((((hd t (hx.trans ht.le)).sub_const (f x)).fun_inv (hf t ht).ne').const_mul (g x))
  have hmono : MonotoneOn H (Ioi x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) (f' := H')
      (fun t ht => (hH t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hH t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hxt : x < t := interior_subset ht
    unfold H'
    rw [sub_nonneg, ← mul_div_assoc, mul_neg, neg_div, neg_div, neg_le_neg_iff,
      div_le_div_iff₀ (pow_pos (sub_pos.mpr hxt) _) (pow_pos (hf t hxt) _)]
    linarith only [hsp x t hx (hx.trans hxt.le)]
  have hle : H y ≤ 0 := by
    apply ge_of_tendsto (tendsto_inv_atTop_zero (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop (y - x)] with r hr
    have hyr : y ≤ r + x := sub_le_iff_le_add.mp hr
    have hxr : r + x ∈ Ioi x := hy.trans_le hyr
    refine (hmono hy hxr hyr).trans ?_
    unfold H
    rw [add_sub_cancel_right]
    exact sub_le_self _ (mul_nonneg (hp x hx).le (inv_nonneg.mpr (hf _ hxr).le))
  unfold H at hle
  rwa [sub_nonpos, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (sub_pos.mpr hy) (hf y hy),
    one_mul] at hle

theorem jmReal (f g : ℝ → ℝ) (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 < g x)
    (hsp : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (f y - f x)^2 ≤ (y-x)^2 * g x * g y)
    (b : ℝ) (hb : 0 ≤ b) : 0 ≤ f b - f 0 ∧ b * g b ≤ f b - f 0 := by
  have hinc : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hp x (interior_subset hx))
  refine ⟨sub_nonneg.mpr (hinc.monotoneOn (mem_Ici.mpr le_rfl) hb hb), ?_⟩
  rcases hb.eq_or_lt with rfl | hpos
  · simp
  let q (x : ℝ) := (f b - f x) / (b - x)
  let q' (x : ℝ) := (-g x * (b - x) - (f b - f x) * -1) / (b - x)^2
  have hq (x : ℝ) (hx : x ∈ Ico 0 b) : HasDerivAt q (q' x) x :=
    ((hd x hx.1).const_sub (f b)).fun_div ((hasDerivAt_id' x).const_sub b) (sub_pos.mpr hx.2).ne'
  have hanti : AntitoneOn q (Ico 0 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _) (f' := q')
      (fun x hx => (hq x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hq x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Ico 0 b := interior_subset hx
    exact div_nonpos_of_nonpos_of_nonneg (by
      linarith only [jmRight f g hd hp hsp hinc x b hx'.1 hx'.2]) (sq_nonneg _)
  have hl : Tendsto q (𝓝[<] b) (𝓝 (g b)) := by
    apply ((hd b hpos.le).tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)).congr
    intro x
    rw [slope_comm, slope_def_field]
  have hle : g b ≤ q 0 := by
    apply le_of_tendsto hl
    filter_upwards [Ico_mem_nhdsLT hpos] with x hx
    exact hanti ⟨le_rfl, hpos⟩ hx hx.1
  unfold q at hle
  rw [sub_zero, le_div_iff₀ hpos, mul_comm] at hle
  exact hle

theorem jmISlice {m : ℕ} (p : Multi m) (i : Fin m) (w : Vec m) :
    ∃ q : Polynomial ℂ,
      (∀ z : ℂ, q.eval z = MvPolynomial.eval₂ Complex.ofRealHom
        (fun j => w j + if j = i then z else 0) p) ∧
      q.derivative.eval 0 = MvPolynomial.eval₂ Complex.ofRealHom w (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Polynomial.C (Complex.ofRealHom a), by simp, by simp⟩
  | add p r ihp ihr =>
    obtain ⟨q, hq, hdq⟩ := ihp
    obtain ⟨t, ht, hdt⟩ := ihr
    exact ⟨q + t, by simp [hq, ht], by simp [hdq, hdt]⟩
  | mul_X p j ih =>
    obtain ⟨q, hq, hdq⟩ := ih
    refine ⟨q * (Polynomial.C (w j) + if j = i then Polynomial.X else 0), ?_, ?_⟩
    · intro z
      by_cases hji : j = i <;> simp [hji, hq, MvPolynomial.eval₂_mul]
    · have h0 : q.eval 0 = MvPolynomial.eval₂ Complex.ofRealHom w p := by simpa using hq 0
      rw [MvPolynomial.pderiv_mul]
      by_cases hji : j = i
      · subst j
        simp [Polynomial.derivative_mul, hdq, h0, MvPolynomial.eval₂_mul]
      · simp [hji, Polynomial.derivative_mul, hdq,
          MvPolynomial.pderiv_X_of_ne hji, MvPolynomial.eval₂_mul]

theorem jmISum (s : Multiset ℂ) (hs : ∀ z ∈ s, z.im ≤ 0) :
    ((s.map fun z => 1 / (0 - z)).sum).im ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    apply add_nonpos
    · rw [one_div, Complex.inv_im, Complex.sub_im, Complex.zero_im, zero_sub, neg_neg]
      exact div_nonpos_of_nonpos_of_nonneg (hs z (by simp)) (Complex.normSq_nonneg _)
    · exact ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)

theorem jmIm {m : ℕ} (p : Multi m) (hp : realStable p) (i : Fin m) (w : Vec m) (hw : upper w) :
    (MvPolynomial.eval₂ Complex.ofRealHom w (MvPolynomial.pderiv i p) /
      MvPolynomial.eval₂ Complex.ofRealHom w p).im ≤ 0 := by
  obtain ⟨q, hq, hdq⟩ := jmISlice p i w
  have h0 : q.eval 0 = MvPolynomial.eval₂ Complex.ofRealHom w p := by simpa using hq 0
  have hn : q.eval 0 ≠ 0 := h0.trans_ne (hp w hw)
  have hqne : q ≠ 0 := by
    intro he
    exact hn (by rw [he, Polynomial.eval_zero])
  rw [← hdq, ← h0, (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hn]
  apply jmISum
  intro z hz
  by_contra! him
  have hr : q.eval z = 0 := (Polynomial.mem_roots hqne).mp hz
  rw [hq] at hr
  refine hp _ ?_ hr
  intro j
  by_cases hji : j = i
  · simpa [hji] using add_pos (hw i) him
  · simpa [hji] using hw j

open MvPolynomial

noncomputable def jmZ {m : ℕ} (z : RV m) (j : Fin m) (a : ℝ) (s : ℂ) : Vec m :=
  fun k => ((z k : ℂ) + a * Complex.I) + if k = j then s else 0

noncomputable def jmEv {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (a : ℝ) (s : ℂ) :=
  eval₂ Complex.ofRealHom (jmZ z j a s) p

theorem jmUpper {m : ℕ} (z : RV m) (j : Fin m) {a : ℝ} {s : ℂ}
    (ha : 0 < a) (hs : 0 < s.im) : upper (jmZ z j a s) := by
  intro k
  by_cases h : k = j <;> simp [jmZ, h] <;> linarith

theorem jmCont {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (s : ℂ) :
    Continuous (fun a => jmEv p z j a s) := by
  unfold jmEv
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X]
    exact hp.mul (by unfold jmZ; fun_prop)

theorem jmDer {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (a : ℝ) (s : ℂ) :
    HasDerivAt (jmEv p z j a) (jmEv (pderiv j p) z j a s) s := by
  unfold jmEv
  induction p using MvPolynomial.induction_on with
  | C a => simp only [pderiv_C, eval₂_zero, eval₂_C]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add,eval₂_add]; exact hp.add hq
  | mul_X p k hp =>
    simp only [pderiv_mul, pderiv_X, eval₂_add, eval₂_mul, eval₂_X]
    apply HasDerivAt.fun_mul hp
    by_cases h : k = j
    · simp only [jmZ,Pi.single_apply,h, ite_true,eval₂_one]
      exact (hasDerivAt_id' _).const_add _
    · simp only [jmZ,Pi.single_apply,h, ite_false,eval₂_zero]
      exact hasDerivAt_const _ _

theorem jmCast {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (x : ℝ) :
    jmEv p z j 0 x = (valR p (z + Pi.single j x) : ℂ) := by
  have e := MvPolynomial.eval₂_comp Complex.ofRealHom (z + Pi.single j x) p
  have u : (⇑Complex.ofRealHom ∘ (z + Pi.single j x)) = jmZ z j 0 x := by
    funext k
    by_cases h : k = j <;> simp [jmZ, h]
  rw [u] at e
  exact e.symm


noncomputable def jmDelta {m : ℕ} (p : Multi m) (i j : Fin m) (v : RV m) : ℝ :=
  (valR (pderiv j (pderiv i p)) v * valR p v - valR (pderiv i p) v *
      valR (pderiv j p) v) / valR p v ^ 2

noncomputable def jmFunc {m : ℕ} (p : Multi m) (z : RV m) (i j : Fin m)
    (a : ℝ) (s : ℂ) := s - jmEv (pderiv i p) z j a s / jmEv p z j a s

theorem jmQDer {m : ℕ} (p : Multi m) (z : RV m) (i j : Fin m) (x : ℝ)
    (hne : valR p (z + Pi.single j x) ≠ 0) :
    HasDerivAt (fun s => jmEv (pderiv i p) z j 0 s / jmEv p z j 0 s)
      (jmDelta p i j (z + Pi.single j x) : ℂ) (x:ℂ) := by
  have hn : jmEv p z j 0 (x:ℂ) ≠ 0 := by rw [jmCast]; exact Complex.ofReal_ne_zero.mpr hne
  have h := (jmDer (pderiv i p) z j 0 x).fun_div (jmDer p z j 0 x) hn
  simp only [jmCast] at h
  simp only [jmDelta, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  exact h

theorem jmBarDer {m : ℕ} (p : Multi m) (z : RV m) (i j : Fin m) (x : ℝ)
    (hne : valR p (z + Pi.single j x) ≠ 0) :
    HasDerivAt (fun t : ℝ => barrier p i (z + Pi.single j t))
      ((valR (pderiv j (pderiv i p)) (z + Pi.single j x) * valR p (z + Pi.single j x) -
        valR (pderiv i p) (z + Pi.single j x) * valR (pderiv j p) (z + Pi.single j x)) /
          valR p (z + Pi.single j x) ^ 2) x := by
  simpa only [jmCast, ← Complex.ofReal_div, Complex.ofReal_re, barrier, jmDelta] using
    (jmQDer p z i j x hne).real_of_complex

noncomputable def jmUp (x t : ℝ) : ℂ := x + (t : ℂ) * Complex.I

theorem jmUpLim (x : ℝ) : Tendsto (jmUp x) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
  have h : Continuous (jmUp x) := by unfold jmUp; fun_prop
  simpa [jmUp] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem jmUpIm (x t : ℝ) : (jmUp x t).im = t := by simp [jmUp]

theorem jmSlope {F : ℂ → ℂ} {x f g : ℝ}
    (hd : HasDerivAt F (g : ℂ) x) (hv : F x = (f : ℂ)) :
    Tendsto (fun t : ℝ => (F (jmUp x t)).im / t) (𝓝[>] 0) (𝓝 g) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)*Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [jmUp] using (show Tendsto (fun t => jmUp 0 t) _ _ from jmUpLim 0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))) Complex.I_ne_zero
  have hl := Complex.continuous_re.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht)
  have calcRe (a : ℂ) (t : ℝ) :
      (((t : ℂ) * Complex.I)⁻¹ * (a - f)).re = a.im / t := by
    rw [← div_eq_inv_mul, mul_comm (t:ℂ), ← div_div, Complex.div_ofReal_re, Complex.div_I]
    simp
  simpa only [Function.comp_def, smul_eq_mul, hv, calcRe, Complex.ofReal_re, jmUp] using hl

theorem jmLimitPick (F : ℝ → ℂ → ℂ) (D : ℂ → ℂ)
    (hd : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.im → DifferentiableAt ℂ (F a) s)
    (hi : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.im → s.im ≤ (F a s).im)
    (hl : ∀ s : ℂ, D s ≠ 0 → Tendsto (fun a => F a s) (𝓝[>] 0) (𝓝 (F 0 s)))
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) (dz : D z ≠ 0) (dw : D w ≠ 0) :
    z.im ≤ (F 0 z).im ∧
    ‖F 0 z - F 0 w‖ ^ 2 * z.im * w.im ≤ ‖z-w‖ ^ 2 * (F 0 z).im * (F 0 w).im := by
  have iz := Complex.continuous_im.continuousAt.tendsto.comp (hl z dz)
  have iw := Complex.continuous_im.continuousAt.tendsto.comp (hl w dw)
  refine ⟨ge_of_tendsto iz ?_, le_of_tendsto_of_tendsto
    (((((hl z dz).sub (hl w dw)).norm.pow 2).mul_const z.im).mul_const w.im)
    ((iz.const_mul (‖z-w‖ ^ 2)).mul iw) ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with a ha using hi a ha z hz
  filter_upwards [self_mem_nhdsWithin] with a ha using
    jmSchwarz (F a) (hd a ha) (fun s hs => hs.trans_le (hi a ha s hs)) z w hz hw


theorem jmEdge (F : ℝ → ℂ → ℂ) (D : ℂ → ℂ)
    (hd : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.im → DifferentiableAt ℂ (F a) s)
    (hi : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.im → s.im ≤ (F a s).im)
    (hl : ∀ s : ℂ, D s ≠ 0 → Tendsto (fun a => F a s) (𝓝[>] 0) (𝓝 (F 0 s)))
    (f g : ℝ → ℝ) (hv : ∀ x : ℝ, F 0 x = (f x : ℂ))
    (hD : Continuous D) (hD0 : ∀ x : ℝ, 0 ≤ x → D x ≠ 0)
    (hder : ∀ x : ℝ, 0 ≤ x → HasDerivAt (F 0) (g x : ℂ) x)
    (b : ℝ) (hb : 0 ≤ b) :
    b ≤ f b - f 0 ∧ b * g b ≤ f b - f 0 := by
  have hlim (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun t => (F 0 (jmUp x t)).im / t) (𝓝[>] 0) (𝓝 (g x)) :=
    jmSlope (hder x hx) (hv x)
  have hev (x : ℝ) (hx : 0 ≤ x) : ∀ᶠ t in 𝓝[>] (0:ℝ), D (jmUp x t) ≠ 0 :=
    ((hD.tendsto _).comp (jmUpLim x)).eventually_ne (hD0 x hx)
  have hpos (x : ℝ) (hx : 0 ≤ x) : 1 ≤ g x := by
    apply ge_of_tendsto (hlim x hx)
    filter_upwards [self_mem_nhdsWithin,hev x hx] with t ht h
    change 0 < t at ht
    have h' : 0 < (jmUp x t).im := (jmUpIm x t).symm ▸ ht
    apply (one_le_div ht).mpr
    simpa only [jmUpIm] using (jmLimitPick F D hd hi hl _ _ h' h' h h).1
  have hsp (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (f y - f x)^2 ≤ (y-x)^2 * g x * g y := by
    have lim (u : ℝ) (hu : 0 ≤ u) : Tendsto (fun t => F 0 (jmUp u t)) (𝓝[>] 0)
        (𝓝 (f u : ℂ)) := hv u ▸ (hder u hu).continuousAt.tendsto.comp (jmUpLim u)
    have hn := ((lim y hy).sub (lim x hx)).norm.pow 2
    have hm := ((jmUpLim y).sub (jmUpLim x)).norm.pow 2
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hn hm
    apply le_of_tendsto_of_tendsto hn ((hm.mul (hlim x hx)).mul (hlim y hy))
    filter_upwards [self_mem_nhdsWithin,hev x hx,hev y hy] with t ht dx dy
    change 0 < t at ht
    have h' (u : ℝ) : 0 < (jmUp u t).im := by rw [jmUpIm]; exact ht
    have h := (jmLimitPick F D hd hi hl _ _ (h' y) (h' x) dy dx).2
    rw [jmUpIm, jmUpIm] at h
    field_simp
    linarith only [h]
  have hreal (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (g x) x := by
    simpa only [hv, Complex.ofReal_re] using (hder x hx).real_of_complex
  refine ⟨?_,(jmReal f g hreal (fun x hx => zero_lt_one.trans_le (hpos x hx)) hsp b hb).2⟩
  have hdf (x : ℝ) (hx : x ∈ Ici (0:ℝ)) := (hreal x hx).sub (hasDerivAt_id' x)
  have hm : MonotoneOn (fun x => f x - x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx =>
      (hdf x hx).continuousAt.continuousWithinAt) (fun x hx =>
      (hdf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    exact (hdf x (interior_subset hx)).deriv.symm ▸ sub_nonneg.mpr (hpos x (interior_subset hx))
  have h := hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hb) hb
  dsimp at h
  linarith


-- Apply the upper half-plane estimate first with a positive imaginary
-- shift in every variable. Only take limits where the denominator is nonzero.
-- Adding the identity to the negative logarithmic derivative makes the
-- boundary slope strictly positive even in the constant case.
theorem prove_claim_24 : claim_24 := by
  intro m p z hp ha i j b hb
  let f := fun t : ℝ => t - barrier p i (z + Pi.single j t)
  let g := fun t : ℝ => 1 - jmDelta p i j (z + Pi.single j t)
  let F := jmFunc p z i j
  let D := jmEv p z j 0
  have hd (a : ℝ) (he : 0 < a) (s : ℂ) (hs : 0 < s.im) : DifferentiableAt ℂ (F a) s := by
    exact ((hasDerivAt_id' s).differentiableAt.sub ((jmDer (pderiv i p) z j a s).differentiableAt.div
      (jmDer p z j a s).differentiableAt (hp _ (jmUpper z j he hs))))
  have hi (a : ℝ) (he : 0 < a) (s : ℂ) (hs : 0 < s.im) : s.im ≤ (F a s).im := by
    dsimp only [F, jmFunc, Complex.sub_im]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (jmIm p hp i _ (jmUpper z j he hs)))
  have hl (s : ℂ) (hne : D s ≠ 0) :
      Tendsto (fun a => F a s) (𝓝[>] 0) (𝓝 (F 0 s)) := by
    exact (tendsto_const_nhds.sub (((jmCont (pderiv i p) z j s).tendsto 0).div
      ((jmCont p z j s).tendsto 0) hne)).mono_left nhdsWithin_le_nhds
  have hv (x : ℝ) : F 0 (x:ℂ) = (f x : ℂ) := by
    simp only [F, f, jmFunc, jmCast, Complex.ofReal_sub, Complex.ofReal_div, barrier]
  have hne (x : ℝ) (hx : 0 ≤ x) : valR p (z + Pi.single j x) ≠ 0 := by
    apply ne_of_gt
    apply ha
    intro k
    by_cases h : k = j <;> simp [h,hx]
  have hD : Continuous D := continuous_iff_continuousAt.mpr
    (fun s => (jmDer p z j 0 s).continuousAt)
  have hD0 (x : ℝ) (hx : 0 ≤ x) : D (x:ℂ) ≠ 0 := by
    rw [show D = jmEv p z j 0 from rfl, jmCast]
    exact Complex.ofReal_ne_zero.mpr (hne x hx)
  have hg (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (F 0) (g x : ℂ) (x:ℂ) := by
    simp only [g, Complex.ofReal_sub, Complex.ofReal_one]
    exact (hasDerivAt_id' _).sub (jmQDer p z i j x (hne x hx))
  obtain ⟨h1,h2⟩ := jmEdge F D hd hi hl f g hv hD hD0 hg b hb
  rw [(jmBarDer p z i j b (hne b hb)).deriv]
  simp only [f, g, Pi.single_zero, add_zero, jmDelta] at h1 h2
  constructor <;> linarith only [h1, h2]

theorem jmEMono {m : ℕ} (p : Multi m) (z t : RV m) (i : Fin m)
    (hp : realStable p) (hz : isAbove p z) (ht : ∀ k, 0 ≤ t k) :
    barrier p i (z + t) ≤ barrier p i z := by
  -- Insert one coordinate at a time, preserving the above-roots condition.
  have step (s : Finset (Fin m)) :
      barrier p i (z + ∑ k ∈ s, Pi.single k (t k)) ≤ barrier p i z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hs : 0 ≤ ∑ k ∈ s, (Pi.single k (t k) : RV m) :=
        Finset.sum_nonneg fun k _ => Pi.single_nonneg.mpr (ht k)
      have ha : isAbove p (z + ∑ k ∈ s, Pi.single k (t k)) := by
        intro u hu
        rw [add_assoc]
        exact hz _ fun k => add_nonneg (hs k) (hu k)
      rw [Finset.sum_insert hj, add_comm (Pi.single j (t j) : RV m), ← add_assoc]
      exact (prove_claim_24 m p _ hp ha i j (t j) (ht j)).1.trans ih
  simpa only [Finset.univ_sum_single] using step Finset.univ

-- [NOTE] ksbarriers.tex L319 uses x+t in the proof for z+t in the statement.
theorem prove_claim_25 : claim_25 := by
  intro m p z i hp hz hi t ht
  have h := (jmEMono p z t i hp hz ht).trans_lt hi
  have hlt := (div_lt_iff₀ (hz t ht)).mp h
  simpa [valR, sub_pos] using hlt

theorem jmEineq (a b u v c δ : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (hj : v / b ≤ 1 - 1 / δ) (hi : u / b ≤ a)
    (hd : u / b ≤ a + δ * ((c * b - u * v) / b ^ 2)) :
    0 < b - v ∧ (u - c) / (b - v) ≤ a := by
  have hv : v / b < 1 := hj.trans_lt (sub_lt_self _ (one_div_pos.mpr hδ))
  have hpos : 0 < b - v := sub_pos.mpr (by simpa using (div_lt_iff₀ hb).mp hv)
  have h1 : 1 ≤ δ * (1 - v / b) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    linarith only [hj]
  -- Multiply the nonnegative drop a - u / b by a factor at least one.
  have h2 := le_mul_of_one_le_left (sub_nonneg.mpr hi) h1
  have h3 : -((c * b - u * v) / b ^ 2) ≤ (1 - v / b) * (a - u / b) := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [h2, hd]
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  field_simp at h3
  apply le_of_mul_le_mul_left _ hb
  linarith only [h3]

-- [REPAIR] L391 uses i for j (see L371,L393), and L386 may divide by zero, so we multiply instead.
-- [REPAIR] L336-L339 require the shifted barrier to exist. We prove (p - ∂ⱼp)(z + δeⱼ) ≠ 0 explicitly since division is total here. This follows from Φʲ ≤ 1 - 1/δ < 1 and monotonicity, with no extra premise.
theorem prove_claim_26 : claim_26 := by
  intro m p z j δ hp hz hδ hj i
  have hb := hz (Pi.single j δ) (Pi.single_nonneg.mpr hδ.le)
  have hv := (prove_claim_24 m p z hp hz j j δ hδ.le).1.trans hj
  obtain ⟨hi, hd⟩ := prove_claim_24 m p z hp hz i j δ hδ.le
  rw [(jmBarDer p z i j δ hb.ne').deriv] at hd
  obtain ⟨hne, hle⟩ := jmEineq (barrier p i z) _ _ _ _ δ hb hδ hv hi hd
  refine ⟨?_, ?_⟩
  · simpa [valR] using hne.ne'
  · simpa [barrier, valR, MvPolynomial.pderiv_comm i j p] using hle

end Sub.S11028
