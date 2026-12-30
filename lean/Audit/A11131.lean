import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11131

open MeasureTheory
open scoped Interval

noncomputable def expo (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

-- [REPAIR] L145-L148: spell out the existence of f' and f'' at each point of the interval using ordinary derivatives, since an undefined derivative defaults to zero. Use e(t) = exp(2πit), as at L267-L270. No monotonicity of f'' is assumed.
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ) (a b m M : ℝ),
    (∀ u ∈ Set.uIcc a b, DifferentiableAt ℝ f u) →
    (∀ u ∈ Set.uIcc a b, DifferentiableAt ℝ (deriv f) u) →
    (MonotoneOn (deriv f) (Set.uIcc a b) ∨ AntitoneOn (deriv f) (Set.uIcc a b)) →
    (MonotoneOn g (Set.uIcc a b) ∨ AntitoneOn g (Set.uIcc a b)) →
    0 < m →
    (∀ u ∈ Set.uIcc a b, m ≤ |deriv (deriv f) u|) →
    (∀ u ∈ Set.uIcc a b, |g u| ≤ M) →
      ‖∫ u in a..b, (g u : ℂ) * expo (f u)‖ ≤ C * M / Real.sqrt m

theorem oscInv (f : ℝ → ℝ) (a b : ℝ) (_hab : a ≤ b)
    (hd : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ f u)
    (hne : ∀ u ∈ Set.Icc a b, deriv f u ≠ 0)
    (hm : MonotoneOn (deriv f) (Set.Icc a b) ∨ AntitoneOn (deriv f) (Set.Icc a b)) :
    MonotoneOn (fun u => (deriv f u)⁻¹) (Set.Icc a b) ∨
    AntitoneOn (fun u => (deriv f u)⁻¹) (Set.Icc a b) := by
  have hconst := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne
    (f := f) (f' := deriv f) (convex_Icc a b)
    (fun u hu => (hd u hu).hasDerivAt.hasDerivWithinAt) hne
  have rev : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      deriv f x ≤ deriv f y → (deriv f y)⁻¹ ≤ (deriv f x)⁻¹ := by
    intro x hx y hy h
    rcases hconst with hn | hp
    · exact (inv_le_inv_of_neg (hn y hy) (hn x hx)).2 h
    · exact inv_anti₀ (hp x hx) h
  rcases hm with hm | hm
  · exact Or.inr (fun x hx y hy h => rev x hx y hy (hm hx hy h))
  · exact Or.inl (fun x hx y hy h => rev y hy x hx (hm hx hy h))

theorem oscWeight (F : ℝ → ℂ) (w : ℝ → ℝ) (a b K M : ℝ)
    (hab : a ≤ b) (hF : IntervalIntegrable F volume a b) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (hw : MonotoneOn w (Set.Icc a b) ∨ AntitoneOn w (Set.Icc a b))
    (hwm : ∀ u ∈ Set.Icc a b, |w u| ≤ M)
    (hsub : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ‖∫ u in x..y, F u‖ ≤ K) :
    ‖∫ u in a..b, (w u : ℂ) * F u‖ ≤ 3 * M * K := by
  let v (t : ℝ) := w t + M
  have hv (t) (ht : t ∈ Set.Icc a b) : 0 ≤ v t ∧ v t ≤ 2*M := by
    obtain ⟨l, r⟩ := abs_le.mp (hwm t ht)
    unfold v
    constructor <;> linarith
  have mono : MonotoneOn v (Set.Icc a b) ∨ AntitoneOn v (Set.Icc a b) := by
    rcases hw with h|h
    · exact Or.inl fun _ hx _ hy hxy => add_le_add_left (h hx hy hxy) _
    · exact Or.inr fun _ hx _ hy hxy => add_le_add_left (h hx hy hxy) _
  have hvInt : IntervalIntegrable (fun t => v t • F t) volume a b := by
    apply intervalIntegrable_iff.mpr
    refine hF.def'.smul_of_top_right (φ := v) ?_
    have hp : MemLp v ⊤ (volume.restrict (Set.Icc a b)) := by
      rcases mono with h|h <;> exact h.memLp_isCompact isCompact_Icc
    exact hp.mono_measure (Measure.restrict_mono_set volume
      (Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc))
  have va := hv a ⟨le_rfl,hab⟩
  have vb := hv b ⟨hab,le_rfl⟩
  have hshift : ‖∫ t in a..b, v t • F t‖ ≤ 2*M*K := by
    rcases mono with h|h
    · obtain ⟨t, ht, hs⟩ :=
        exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn hab va.1 h hF
      exact hs.trans ((mul_le_mul_of_nonneg_left (hsub t b ht.1 ht.2 le_rfl) vb.1).trans
        (mul_le_mul_of_nonneg_right vb.2 hk))
    · obtain ⟨t, ht, hs⟩ :=
        exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn hab vb.1 h hF
      exact hs.trans ((mul_le_mul_of_nonneg_left (hsub a t le_rfl ht.1 ht.2) va.1).trans
        (mul_le_mul_of_nonneg_right va.2 hk))
  have hconst : ‖∫ t in a..b, M • F t‖ ≤ M*K := by
    rw [intervalIntegral.integral_smul, norm_smul, Real.norm_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (hsub a b le_rfl hab le_rfl) hm
  have eq (t : ℝ) : (w t : ℂ) * F t = v t • F t - M • F t := by
    rw [← sub_smul, show v t - M = w t by exact add_sub_cancel_right _ _, Complex.real_smul]
  simp_rw [eq]
  rw [intervalIntegral.integral_sub hvInt (show IntervalIntegrable (fun t => M • F t)
    volume a b from hF.smul M)]
  exact (norm_sub_le _ _).trans ((add_le_add hshift hconst).trans (by linarith))

theorem oscFTC (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ f u)
    (hi : IntervalIntegrable (deriv f) volume a b) :
    IntervalIntegrable (fun u => (↑(deriv f u) : ℂ) * expo (f u)) volume a b ∧
    ‖∫ u in a..b, (↑(deriv f u) : ℂ) * expo (f u)‖ ≤ 1 := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by simp [c]
  have hcont : ContinuousOn (fun u => expo (f u)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hfc : ContinuousOn f (Set.Icc a b) :=
      fun u hu => (hd u hu).continuousAt.continuousWithinAt
    unfold expo
    fun_prop
  have hint : IntervalIntegrable (fun u => (↑(deriv f u) : ℂ) * expo (f u)) volume a b := by
    simpa only [Complex.real_smul] using hi.smul_continuousOn hcont
  refine ⟨hint, ?_⟩
  have had (u : ℝ) (hu : u ∈ Set.uIcc a b) :
      HasDerivAt (fun x => expo (f x) / c) ((↑(deriv f u) : ℂ) * expo (f u)) u := by
    rw [Set.uIcc_of_le hab] at hu
    have H := (((hd u hu).hasDerivAt.ofReal_comp.const_mul c).cexp).div_const c
    convert H using 1
    · rfl
    change (↑(deriv f u) : ℂ) * expo (f u) = expo (f u) * (c * (↑(deriv f u) : ℂ)) / c
    rw [mul_comm c, ← mul_assoc, mul_div_cancel_right₀ _ hc, mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt had hint, ← sub_div, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr hc)]
  have he (x : ℝ) : ‖expo x‖ = 1 := by simp [expo, Complex.norm_exp]
  apply (norm_sub_le _ _).trans
  rw [he, he]
  simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I]
  linarith [Real.pi_gt_three]

-- First derivative estimate, with a concrete constant.
theorem oscFirst (f g : ℝ → ℝ) (a b m M : ℝ) (hab : a ≤ b)
    (hmono : MonotoneOn (deriv f) (Set.Icc a b) ∨ AntitoneOn (deriv f) (Set.Icc a b))
    (hg : MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b)) (hm : 0 < m)
    (hf : ∀ u ∈ Set.Icc a b, m ≤ |deriv f u|)
    (hM : ∀ u ∈ Set.Icc a b, |g u| ≤ M) :
    ‖∫ u in a..b, (g u : ℂ) * expo (f u)‖ ≤ 9 * M / m := by
  have hne (u : ℝ) (hu : u ∈ Set.Icc a b) : deriv f u ≠ 0 :=
    abs_pos.mp (hm.trans_le (hf u hu))
  have hd (u : ℝ) (hu : u ∈ Set.Icc a b) : DifferentiableAt ℝ f u :=
    differentiableAt_of_deriv_ne_zero (hne u hu)
  have hinv := oscInv f a b hab hd hne hmono
  have hpos : 0 ≤ M := (abs_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab))
  have hi : IntervalIntegrable (fun u => expo (f u)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro u hu
    have hfcont := (hd u hu).continuousAt
    exact (show ContinuousAt (fun z => expo (f z)) u by unfold expo; fun_prop).continuousWithinAt
  have hsub (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
      ‖∫ u in x..y, expo (f u)‖ ≤ 3 * m⁻¹ := by
    have hS := Set.Icc_subset_Icc hax hyb
    have hdi (u : ℝ) (hu : u ∈ Set.Icc x y) := hd u (hS hu)
    have hdf (r s : ℝ) (hxr : x ≤ r) (hrs : r ≤ s) (hsy : s ≤ y) :=
      oscFTC f r s hrs (fun u hu => hdi u (Set.Icc_subset_Icc hxr hsy hu)) (by
        have hsub' : Set.uIcc r s ⊆ Set.Icc a b := by
          rw [Set.uIcc_of_le hrs]
          exact (Set.Icc_subset_Icc hxr hsy).trans hS
        rcases hmono with h|h
        · exact (h.mono hsub').intervalIntegrable
        · exact (h.mono hsub').intervalIntegrable)
    have hw := oscWeight (fun u => ((deriv f u : ℝ) : ℂ) * expo (f u))
      (fun u => (deriv f u)⁻¹) x y 1 m⁻¹ hxy (hdf x y le_rfl hxy le_rfl).1
      zero_le_one (by positivity) (hinv.imp (fun h => h.mono hS) (fun h => h.mono hS))
      (fun u hu => by rw [abs_inv]; exact inv_anti₀ hm (hf u (hS hu)))
      (fun r s hr hrs hs => (hdf r s hr hrs hs).2)
    rw [mul_one] at hw
    refine le_trans (le_of_eq (congrArg norm (intervalIntegral.integral_congr ?_))) hw
    rw [Set.uIcc_of_le hxy]
    intro u hu
    have hn : ((deriv f u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne u (hS hu)
    simp only [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  refine (oscWeight _ g a b _ M hab hi (by positivity) hpos hg hM hsub).trans_eq ?_
  ring

-- The point t where |F| is smallest plays the role of a zero even
-- if F does not vanish. Here F will be the first derivative.
theorem oscGrowth (F : ℝ → ℝ) (a b m : ℝ) (hab : a ≤ b)
    (hd : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ F u)
    (hl : ∀ u ∈ Set.Icc a b, m ≤ |deriv F u|) :
    ∃ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b, m * |u-t| ≤ |F u| := by
  have hc : ContinuousOn F (Set.Icc a b) := fun _ h => (hd _ h).continuousAt.continuousWithinAt
  obtain ⟨t,ht,small⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hc.abs
  have line (x y) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (lt : x < y) :
      m * |y-x| ≤ |F y - F x| := by
    have sub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
    obtain ⟨z,hz,eq⟩ := exists_deriv_eq_slope F lt (hc.mono sub)
      (fun u hu => (hd u (sub (Set.Ioo_subset_Icc_self hu))).differentiableWithinAt)
    have h := hl z (sub (Set.Ioo_subset_Icc_self hz))
    rw [eq,abs_div,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr lt.ne'))] at h
    exact h
  refine ⟨t,ht,?_⟩
  intro u hu
  have diff : m * |u-t| ≤ |F u - F t| := by
    rcases lt_trichotomy t u with l|e|l
    · exact line t u ht hu l
    · simp [e]
    rw [abs_sub_comm,abs_sub_comm (F u)]
    exact line u t hu ht l
  apply diff.trans
  have upper : |F t| ≤ |F u| := small hu
  have zero (h : (0:ℝ) ∈ F '' Set.Icc a b) : F t = 0 := by
    obtain ⟨v,hv,eq⟩ := h
    have bound : |F t| ≤ |F v| := small hv
    simpa [eq] using bound
  rcases le_total 0 (F t) with z|z <;> rcases le_total 0 (F u) with w|w
  · rw [abs_of_nonneg z,abs_of_nonneg w] at upper
    rw [abs_of_nonneg (sub_nonneg.mpr upper),abs_of_nonneg w]
    linarith
  · rw [zero (isPreconnected_Icc.intermediate_value hu ht hc ⟨w,z⟩),sub_zero]
  · rw [zero (isPreconnected_Icc.intermediate_value ht hu hc ⟨z,w⟩),sub_zero]
  rw [abs_of_nonpos z,abs_of_nonpos w] at upper
  rw [abs_of_nonpos (by linarith : F u - F t ≤ 0),abs_of_nonpos w]
  linarith

theorem oscSecond (f g : ℝ → ℝ) (a b m M : ℝ) (hab : a ≤ b)
    (hf : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ f u)
    (hd : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) u)
    (hmono : MonotoneOn (deriv f) (Set.Icc a b) ∨ AntitoneOn (deriv f) (Set.Icc a b))
    (hg : MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b)) (hm : 0 < m)
    (hl : ∀ u ∈ Set.Icc a b, m ≤ |deriv (deriv f) u|)
    (hM : ∀ u ∈ Set.Icc a b, |g u| ≤ M) :
    ‖∫ u in a..b, (g u : ℂ) * expo (f u)‖ ≤ 20 * M / Real.sqrt m := by
  let F (u : ℝ) : ℂ := (g u : ℂ) * expo (f u)
  let s := Real.sqrt m
  have hs : 0 < s := Real.sqrt_pos.mpr hm
  have mp : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl,hab⟩)
  have integrable (x y : ℝ) (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) :
      IntervalIntegrable F volume x y := by
    have sub : Set.uIcc x y ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le xy]
      exact Set.Icc_subset_Icc ax yb
    have gi : IntervalIntegrable g volume x y := by
      rcases hg with h|h <;> exact (h.mono sub).intervalIntegrable
    have ce : ContinuousOn (fun u => expo (f u)) (Set.uIcc x y) := by
      have cf : ContinuousOn f (Set.uIcc x y) :=
        fun u hu => (hf u (sub hu)).continuousAt.continuousWithinAt
      unfold expo
      fun_prop
    simpa only [Complex.real_smul] using gi.smul_continuousOn ce
  obtain ⟨t,⟨at',tb⟩,growth⟩ := oscGrowth (deriv f) a b m hab hd hl
  -- Apply the first derivative test outside the middle interval.
  have outside (x y : ℝ) (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b)
      (far : x < y → ∀ u ∈ Set.Icc x y, 1/s ≤ |u-t|) :
      ‖∫ u in x..y, F u‖ ≤ 9*M/s := by
    rcases xy.eq_or_lt with eq|lt
    · rw [eq,intervalIntegral.integral_same,norm_zero]
      positivity
    have sub := Set.Icc_subset_Icc ax yb
    apply oscFirst f g x y s M xy (hmono.imp (fun h => h.mono sub) (fun h => h.mono sub))
      (hg.imp (fun h => h.mono sub) (fun h => h.mono sub)) hs _ (fun u hu => hM u (sub hu))
    intro u hu
    have ss : s*s = m := Real.mul_self_sqrt hm.le
    have eq : s = m*(1/s) := by rw [← mul_div_assoc,mul_one,eq_div_iff hs.ne'];exact ss
    exact eq.le.trans ((mul_le_mul_of_nonneg_left (far lt u hu) hm.le).trans (growth u (sub hu)))
  let x := max a (t-1/s)
  let y := min b (t+1/s)
  have ax : a ≤ x := le_max_left _ _
  have yb : y ≤ b := min_le_left _ _
  have sp : 0 < 1/s := by positivity
  have xt : x ≤ t := max_le at' (by linarith)
  have ty : t ≤ y := le_min tb (by linarith)
  have xy := xt.trans ty
  have left := outside a x le_rfl ax (xt.trans tb) (by
    intro lt u hu
    have mx : x = t-1/s := max_eq_right ((lt_max_iff.mp lt).resolve_left (lt_irrefl _)).le
    exact le_trans (by linarith only [hu.2,mx] : 1/s ≤ -(u-t)) (neg_le_abs _))
  have right := outside y b (at'.trans ty) yb le_rfl (by
    intro lt u hu
    have my : y = t+1/s := min_eq_right ((min_lt_iff.mp lt).resolve_left (lt_irrefl _)).le
    exact le_trans (by linarith only [hu.1,my] : 1/s ≤ u-t) (le_abs_self _))
  have mid : ‖∫ u in x..y, F u‖ ≤ 2*M/s := by
    have len : |y-x| ≤ 2/s := by
      rw [abs_of_nonneg (sub_nonneg.mpr xy)]
      have l : t-1/s ≤ x := le_max_right _ _
      have r : y ≤ t+1/s := min_le_right _ _
      rw [show (2:ℝ)/s = 1/s + 1/s by ring]
      linarith only [l,r]
    have bound (u : ℝ) (h : u ∈ Set.uIoc x y) : ‖F u‖ ≤ M := by
      have ux := Set.uIoc_subset_uIcc h
      rw [Set.uIcc_of_le xy] at ux
      have gbound := hM u (Set.Icc_subset_Icc ax yb ux)
      simpa [F,expo,norm_mul,Complex.norm_exp] using gbound
    exact (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans
      ((mul_le_mul_of_nonneg_left len mp).trans_eq (by ring))
  change ‖∫ u in a..b, F u‖ ≤ 20*M/s
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable a y le_rfl (at'.trans ty) yb) (integrable y b (at'.trans ty) yb le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
    (integrable a x le_rfl ax (xt.trans tb)) (integrable x y ax xy yb)]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add left mid))
    right).trans_eq (by ring))

theorem prove_claim_1 : claim_1 := by
  refine ⟨20,by norm_num,?_⟩
  intro f g a b m M hf hd mono hg hm hl hM
  rcases le_total a b with h|h
  · rw [Set.uIcc_of_le h] at hf hd mono hg hl hM
    exact oscSecond f g a b m M h hf hd mono hg hm hl hM
  rw [Set.uIcc_of_ge h] at hf hd mono hg hl hM
  rw [intervalIntegral.integral_symm,norm_neg]
  exact oscSecond f g b a m M h hf hd mono hg hm hl hM

end Audit.A11131
