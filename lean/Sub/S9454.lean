import Mathlib
import Audit.A9035

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9454

open Audit.A9035 Filter Topology

theorem auxProdRpow {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) (lam : ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∏ i ∈ s, g i) ^ lam = ∏ i ∈ s, (g i) ^ lam := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem prove_claim_1 : claim_1 := by
  intro A _ _ P hP
  classical
  obtain ⟨hPnn, hPsum⟩ := hP
  have hex : ∃ a, 0 < P a := by
    by_contra hcon
    push_neg at hcon
    have : ∑ a, P a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (hcon a) (hPnn a)
    rw [hPsum] at this
    norm_num at this
  obtain ⟨a0, ha0⟩ := hex
  have hcardA : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨a0⟩
  set ψ : ℝ → ℝ := fun s => Real.logb 2 (∑ a, (P a) ^ (1 - s)) with hψdef
  set beta : ℝ → ℝ := fun α => if α < 1 then
      |(ψ (Real.sqrt α) + α) / Real.sqrt α - entropy P| + α
    else Real.logb 2 (Fintype.card A : ℝ) + |entropy P| + 1 + α with hbetadef
  have hψ0 : ψ 0 = 0 := by
    simp [hψdef, hPsum]
  have htermderiv : ∀ a, HasDerivAt (fun s : ℝ => (P a) ^ (1 - s))
      (-(P a) * Real.log (P a)) 0 := by
    intro a
    by_cases hPa : P a = 0
    · have hev : (fun s : ℝ => (P a) ^ (1 - s)) =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
        rw [hPa]
        exact Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hs))
      have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
      simpa [hPa] using h0
    · have hPa' : 0 < P a := lt_of_le_of_ne (hPnn a) (Ne.symm hPa)
      have heq : (fun s : ℝ => (P a) ^ (1 - s)) =
          fun s : ℝ => Real.exp (Real.log (P a) * (1 - s)) :=
        funext fun s => Real.rpow_def_of_pos hPa' _
      rw [heq]
      have h1 : HasDerivAt (fun s => Real.log (P a) * (1 - s))
          (-(Real.log (P a))) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul (Real.log (P a))
      have h2 := h1.exp
      convert h2 using 1
      simp [Real.exp_log hPa']
  have hderivSum : HasDerivAt (fun s : ℝ => ∑ a, (P a) ^ (1 - s))
      (∑ a, -(P a) * Real.log (P a)) 0 := by
    have hsum := HasDerivAt.sum (u := Finset.univ)
      (A := fun a (s : ℝ) => (P a) ^ (1 - s))
      (A' := fun a => -(P a) * Real.log (P a))
      (fun a _ => htermderiv a)
    have heqfun : (∑ i, fun s : ℝ => (P i) ^ (1 - s)) =
        fun s : ℝ => ∑ a, (P a) ^ (1 - s) := by
      ext s
      simp [Finset.sum_apply]
    rw [heqfun] at hsum
    exact hsum
  have hψderiv : HasDerivAt ψ (entropy P) 0 := by
    have heq : ψ = fun s => Real.log (∑ a, (P a) ^ (1 - s)) / Real.log 2 :=
      funext fun s => by simp [hψdef, Real.logb]
    rw [heq]
    have hsum0 : (∑ a, (P a) ^ (1 - (0 : ℝ))) = 1 := by simp [hPsum]
    have hlog := hderivSum.log (by rw [hsum0]; norm_num)
    have hdiv := hlog.div_const (Real.log 2)
    convert hdiv using 1
    rw [hsum0]
    calc entropy P = -(∑ a, P a * (Real.log (P a) / Real.log 2)) := by
          simp [entropy, Real.logb]
      _ = (∑ a, -(P a) * Real.log (P a)) / Real.log 2 := by
          rw [Finset.sum_div, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = (∑ a, -(P a) * Real.log (P a)) / 1 / Real.log 2 := by ring
  have hslope : Tendsto (fun s => ψ s / s) (𝓝[Set.Ioi 0] 0) (𝓝 (entropy P)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hψderiv
    have hmono : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)
    have h2 := h.mono_left hmono
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope, hψ0, vsub_eq_sub, sub_zero, smul_eq_mul]
    rw [div_eq_mul_inv, mul_comm]
  have hsqrtT : Tendsto Real.sqrt (𝓝[Set.Ioi 0] 0) (𝓝[Set.Ioi 0] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont := Real.continuous_sqrt.continuousAt (x := (0 : ℝ))
      simpa using hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact Real.sqrt_pos.mpr hα
  have hcomp : Tendsto (fun α => ψ (Real.sqrt α) / Real.sqrt α)
      (𝓝[Set.Ioi 0] 0) (𝓝 (entropy P)) := hslope.comp hsqrtT
  have hsqrt0 : Tendsto Real.sqrt (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    hsqrtT.mono_right nhdsWithin_le_nhds
  have hid0 : Tendsto (fun α : ℝ => α) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  use beta
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    by_cases hα1 : α < 1
    · simp only [hbetadef, if_pos hα1]
      have : (0 : ℝ) ≤ |(ψ (Real.sqrt α) + α) / Real.sqrt α - entropy P| :=
        abs_nonneg _
      linarith
    · simp only [hbetadef, if_neg hα1]
      have hlognn : (0 : ℝ) ≤ Real.logb 2 (Fintype.card A : ℝ) := by
        apply Real.logb_nonneg (by norm_num)
        exact_mod_cast hcardA
      have habs : (0 : ℝ) ≤ |entropy P| := abs_nonneg _
      linarith
  · have hexpr : Tendsto (fun α => |(ψ (Real.sqrt α) + α) / Real.sqrt α - entropy P| + α)
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have heq : (fun α => |(ψ (Real.sqrt α) + α) / Real.sqrt α - entropy P| + α)
          =ᶠ[𝓝[Set.Ioi 0] 0]
          fun α => |ψ (Real.sqrt α) / Real.sqrt α + Real.sqrt α - entropy P| + α := by
        filter_upwards [self_mem_nhdsWithin] with α hα
        have h1 : (ψ (Real.sqrt α) + α) / Real.sqrt α =
            ψ (Real.sqrt α) / Real.sqrt α + Real.sqrt α := by
          rw [add_div, Real.div_sqrt]
        rw [h1]
      refine Tendsto.congr' heq.symm ?_
      have hlim := ((hcomp.add hsqrt0).sub_const (entropy P)).abs.add hid0
      simpa using hlim
    refine Tendsto.congr' ?_ hexpr
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with α hα1
    have hα1' : α < 1 := hα1
    simp only [hbetadef, if_pos hα1']
  · intro α hα m n f hn hf hsupp hKL
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    by_cases hα1 : α < 1
    · -- main tilted bound
      set s : ℝ := Real.sqrt α with hsdef
      set lam : ℝ := 1 - s with hlamdef
      have hspos : 0 < s := Real.sqrt_pos.mpr hα
      have hslt1 : s < 1 := by
        have h := Real.sqrt_lt_sqrt hα.le hα1
        rwa [Real.sqrt_one] at h
      have hlampos : 0 < lam := by rw [hlamdef]; linarith
      have hlamle : lam ≤ 1 := by rw [hlamdef]; linarith [hspos.le]
      set Sfin : Finset (Fin n → A) := Finset.univ.image f with hSfindef
      have hScard : Sfin.card = 2 ^ m := by
        rw [hSfindef, Finset.card_image_of_injective _ hf, Finset.card_univ]
        simp [Fintype.card_fun]
      have hQ : ∀ y ∈ Sfin, pushProb m n f y = ((2 : ℝ) ^ m)⁻¹ := by
        intro y hy
        rw [hSfindef, Finset.mem_image] at hy
        obtain ⟨x, _, hx⟩ := hy
        have hfilter : (Finset.univ.filter (fun z : Fin m → Bool => f z = y)) = {x} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hz
            apply hf
            rw [hz, ← hx]
          · intro hz
            rw [hz, ← hx]
        simp [pushProb, hfilter, div_eq_inv_mul]
      have hQ0 : ∀ y ∉ Sfin, pushProb m n f y = 0 := by
        intro y hy
        have hfilter : (Finset.univ.filter (fun z : Fin m → Bool => f z = y)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z _
          intro hz
          apply hy
          rw [hSfindef, Finset.mem_image]
          exact ⟨z, Finset.mem_univ z, hz⟩
        simp [pushProb, hfilter]
      have hRnn : ∀ y, 0 ≤ prodProb P n y := by
        intro y
        simp only [prodProb]
        exact Finset.prod_nonneg fun i _ => hPnn (y i)
      have hRpos : ∀ y ∈ Sfin, 0 < prodProb P n y := by
        intro y hy
        refine lt_of_le_of_ne (hRnn y) ?_
        intro hR0
        have hQy := hsupp y hR0.symm
        rw [hQ y hy] at hQy
        exact (inv_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).ne' hQy
      have hKLexpr : klDiv (pushProb m n f) (prodProb P n) =
          -(m : ℝ) - ((2 : ℝ) ^ m)⁻¹ *
            ∑ y ∈ Sfin, Real.logb 2 (prodProb P n y) := by
        have hrestrict : klDiv (pushProb m n f) (prodProb P n) =
            ∑ y ∈ Sfin, pushProb m n f y *
              Real.logb 2 (pushProb m n f y / prodProb P n y) := by
          rw [klDiv]
          apply (Finset.sum_subset (Finset.subset_univ Sfin) ?_).symm
          intro y _ hy
          rw [hQ0 y hy]
          simp
        rw [hrestrict]
        have hterm : ∀ y ∈ Sfin, pushProb m n f y *
            Real.logb 2 (pushProb m n f y / prodProb P n y) =
            ((2 : ℝ) ^ m)⁻¹ * (-(m : ℝ) - Real.logb 2 (prodProb P n y)) := by
          intro y hy
          rw [hQ y hy]
          have hQne : ((2 : ℝ) ^ m)⁻¹ ≠ 0 := by positivity
          have hRne : prodProb P n y ≠ 0 := (hRpos y hy).ne'
          rw [Real.logb_div hQne hRne, Real.logb_inv, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          simp
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul]
        push_cast
        field_simp
      have hKLle : klDiv (pushProb m n f) (prodProb P n) ≤ (n : ℝ) * α := by
        have h := mul_le_mul_of_nonneg_left hKL hnR.le
        have heq : (n : ℝ) * (1 / (n : ℝ) * klDiv (pushProb m n f) (prodProb P n)) =
            klDiv (pushProb m n f) (prodProb P n) := by field_simp
        rw [heq] at h
        exact h
      have havg : -(m : ℝ) - (n : ℝ) * α ≤
          ((2 : ℝ) ^ m)⁻¹ * ∑ y ∈ Sfin, Real.logb 2 (prodProb P n y) := by
        linarith [hKLexpr.le, hKLle]
      -- Jensen lower bound
      have hJensen : Real.exp (lam * Real.log 2 * (-(m : ℝ) - (n : ℝ) * α)) ≤
          ((2 : ℝ) ^ m)⁻¹ * ∑ y ∈ Sfin, (prodProb P n y) ^ lam := by
        have hw : ∀ y ∈ Sfin, (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := fun y _ => by positivity
        have hwsum : (∑ _y ∈ Sfin, ((2 : ℝ) ^ m)⁻¹) = 1 := by
          rw [Finset.sum_const, hScard, nsmul_eq_mul]
          push_cast
          field_simp
        have hJ := convexOn_exp.map_sum_le hw hwsum
          (s := Set.univ) (f := Real.exp)
          (w := fun _ => ((2 : ℝ) ^ m)⁻¹)
          (p := fun y => lam * Real.log (prodProb P n y))
          (fun y _ => Set.mem_univ _)
        have hRHS : (∑ y ∈ Sfin, ((2 : ℝ) ^ m)⁻¹ • Real.exp (lam * Real.log (prodProb P n y))) =
            ((2 : ℝ) ^ m)⁻¹ * ∑ y ∈ Sfin, (prodProb P n y) ^ lam := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          rw [smul_eq_mul, Real.rpow_def_of_pos (hRpos y hy)]
          congr 2
          ring
        have hLHSarg : (∑ y ∈ Sfin, ((2 : ℝ) ^ m)⁻¹ • (lam * Real.log (prodProb P n y))) =
            lam * Real.log 2 *
              (((2 : ℝ) ^ m)⁻¹ * ∑ y ∈ Sfin, Real.logb 2 (prodProb P n y)) := by
          rw [Finset.mul_sum]
          rw [Finset.sum_congr rfl (g := fun y => lam * Real.log 2 *
            (((2 : ℝ) ^ m)⁻¹ * Real.logb 2 (prodProb P n y))) ?_]
          · rw [← Finset.mul_sum]
          · intro y hy
            rw [smul_eq_mul, Real.logb]
            have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
            field_simp
        rw [hRHS, hLHSarg] at hJ
        refine le_trans ?_ hJ
        apply Real.exp_le_exp.mpr
        have hcoef : (0 : ℝ) ≤ lam * Real.log 2 :=
          mul_nonneg hlampos.le (Real.log_nonneg (by norm_num))
        exact mul_le_mul_of_nonneg_left havg hcoef
      -- upper bound by factorisation
      have hUpper : (∑ y ∈ Sfin, (prodProb P n y) ^ lam) ≤
          (∑ a, (P a) ^ lam) ^ n := by
        calc (∑ y ∈ Sfin, (prodProb P n y) ^ lam)
            ≤ ∑ y : Fin n → A, (prodProb P n y) ^ lam := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sfin)
              intro y _ _
              exact Real.rpow_nonneg (hRnn y) lam
          _ = ∑ y : Fin n → A, ∏ i, (P (y i)) ^ lam := by
              apply Finset.sum_congr rfl
              intro y _
              simp only [prodProb]
              exact auxProdRpow Finset.univ (fun i => P (y i)) lam
                (fun i _ => hPnn (y i))
          _ = ∏ _i : Fin n, ∑ a, (P a) ^ lam :=
              (Fintype.prod_sum (fun _i a => (P a) ^ lam)).symm
          _ = (∑ a, (P a) ^ lam) ^ n := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hcomb : (2 : ℝ) ^ ((1 - lam) * (m : ℝ) - lam * (n : ℝ) * α) ≤
          (∑ a, (P a) ^ lam) ^ n := by
        have h1 : (2 : ℝ) ^ m * Real.exp (lam * Real.log 2 * (-(m : ℝ) - (n : ℝ) * α)) ≤
            ∑ y ∈ Sfin, (prodProb P n y) ^ lam := by
          have h := mul_le_mul_of_nonneg_left hJensen
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
          have heq : (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ *
              ∑ y ∈ Sfin, (prodProb P n y) ^ lam) =
              ∑ y ∈ Sfin, (prodProb P n y) ^ lam := by
            field_simp
          rwa [heq] at h
        refine le_trans ?_ (le_trans h1 hUpper)
        have hexp : Real.exp (lam * Real.log 2 * (-(m : ℝ) - (n : ℝ) * α)) =
            (2 : ℝ) ^ (-(lam * ((m : ℝ) + (n : ℝ) * α))) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
        rw [hexp, ← Real.rpow_natCast (2 : ℝ) m,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hexpEq : (1 - lam) * (m : ℝ) - lam * (n : ℝ) * α =
            (m : ℝ) + -(lam * ((m : ℝ) + (n : ℝ) * α)) := by ring
        rw [hexpEq]
      have hsumpos : (0 : ℝ) < ∑ a, (P a) ^ lam := by
        apply Finset.sum_pos' (fun a _ => Real.rpow_nonneg (hPnn a) lam)
        exact ⟨a0, Finset.mem_univ a0, Real.rpow_pos_of_pos ha0 lam⟩
      have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
        (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos hsumpos n)).mpr hcomb
      rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hlog
      have hψs : ψ s = Real.logb 2 (∑ a, (P a) ^ lam) := by
        simp only [hψdef, hlamdef]
      have hkey : s * (m : ℝ) ≤ (n : ℝ) * ψ s + (n : ℝ) * α := by
        rw [hψs]
        have hlamnα : lam * (n : ℝ) * α ≤ (n : ℝ) * α := by
          have hnn : (0 : ℝ) ≤ (n : ℝ) * α := by positivity
          nlinarith [hlamle, hnn]
        have hs1 : s = 1 - lam := by rw [hlamdef]; ring
        nlinarith [hlog, hlamnα, hs1.le, hs1.ge]
      have hmn : (m : ℝ) / (n : ℝ) ≤ (ψ s + α) / s := by
        rw [div_le_iff₀ hnR, div_mul_eq_mul_div, le_div_iff₀ hspos]
        nlinarith [hkey]
      have hbeta : beta α = |(ψ s + α) / s - entropy P| + α := by
        simp only [hbetadef, if_pos hα1, hsdef]
      rw [hbeta]
      have habs := le_abs_self ((ψ s + α) / s - entropy P)
      linarith [hmn, habs, hα.le]
    · -- counting bound for large α
      have hcardle : 2 ^ m ≤ (Fintype.card A) ^ n := by
        have h := Fintype.card_le_of_injective f hf
        simpa [Fintype.card_fun] using h
      have hmn : (m : ℝ) / (n : ℝ) ≤ Real.logb 2 (Fintype.card A : ℝ) := by
        have hlog : Real.logb 2 ((2 : ℝ) ^ m) ≤
            Real.logb 2 ((Fintype.card A : ℝ) ^ n) := by
          apply (Real.logb_le_logb (by norm_num) (by positivity)
            (pow_pos (by exact_mod_cast hcardA : (0 : ℝ) < (Fintype.card A : ℝ)) n)).mpr
          have hcast : ((2 ^ m : ℕ) : ℝ) ≤ (((Fintype.card A) ^ n : ℕ) : ℝ) := by
            exact_mod_cast hcardle
          push_cast at hcast
          exact hcast
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
        simp only [mul_one] at hlog
        rw [div_le_iff₀ hnR]
        linarith [hlog]
      have hbeta : beta α =
          Real.logb 2 (Fintype.card A : ℝ) + |entropy P| + 1 + α := by
        simp only [hbetadef, if_neg hα1]
      rw [hbeta]
      have habs : -(entropy P) ≤ |entropy P| := neg_le_abs _
      linarith [hmn, habs, hα.le]

end Sub.S9454
