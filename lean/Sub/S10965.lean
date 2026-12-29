import Mathlib
import Audit.A7347

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10965

open Audit.A7347 MeasureTheory
open scoped Interval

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

-- [REPAIR] L138-L141: take a ≤ b as in the paper's integration interval. The bound for reversed limits follows by swapping them. The derivative is taken on [a,b] for a real function on ℝ.
-- [REPAIR] L140 and L267-L270: use the usual e(t) = exp(2πit). In L143 the proof is a reference. Here we give an independent bound with absolute constant 9.
theorem prove_claim_2 : claim_2 := by
  refine ⟨9, by norm_num, ?_⟩
  intro f g a b m M hab hmono hg hm hf hM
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

end Sub.S10965
