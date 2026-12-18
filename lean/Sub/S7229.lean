import Mathlib
import Audit.A6087

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7229

theorem valley_existence (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ x, 0 < x → DifferentiableAt ℝ f x)
    (hneg : ∀ x, 0 < x → x < c → deriv f x < 0)
    (hpos : ∀ x, c < x → 0 < deriv f x)
    (hzero : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htop : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∃ z : ℝ, 0 < z ∧ z < c ∧ f z = 0 ∧
      (∀ x, 0 < x → x < z → 0 < f x) ∧
      (∀ x, z < x → f x < 0) := by
  have hcont : ContinuousOn f (Set.Ioi 0) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn f (Set.Ioc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 c)
    · exact hcont.mono (fun x hx => hx.1)
    · intro x hx
      rw [interior_Ioc] at hx
      exact hneg x hx.1 hx.2
  have hmono : StrictMonoOn f (Set.Ici c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici c)
    · exact hcont.mono (fun x hx => lt_of_lt_of_le hc hx)
    · intro x hx
      rw [interior_Ici] at hx
      exact hpos x hx
  have hle : ∀ y, c ≤ y → f y ≤ 0 := by
    intro y hy
    apply ge_of_tendsto htop
    exact Filter.eventually_atTop.2 ⟨y, fun x hx => hmono.monotoneOn hy (hy.trans hx) hx⟩
  have hlt : ∀ y, c ≤ y → f y < 0 := by
    intro y hy
    exact (hmono hy (by linarith : c ≤ y + 1) (by linarith)).trans_le
      (hle (y + 1) (by linarith))
  have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < x ∧ x < c ∧ 0 < f x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds,
      hzero.eventually (Filter.eventually_gt_atTop 0)] with x hx hxc hfx
    exact ⟨hx, hxc, hfx⟩
  obtain ⟨b, hb, hbc, hfb⟩ := hev.exists
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hbc.le
    (hcont.mono (fun x hx => lt_of_lt_of_le hb hx.1))
    (show (0 : ℝ) ∈ Set.Icc (f c) (f b) from ⟨(hlt c le_rfl).le, hfb.le⟩)
  have hz0 : 0 < z := hb.trans_le hz.1
  have hzc : z < c := lt_of_le_of_ne hz.2 (by
    intro he
    have := hlt c le_rfl
    rw [he] at hfz
    linarith)
  refine ⟨z, hz0, hzc, hfz, ?_, ?_⟩
  · intro x hx hxz
    have := hanti ⟨hx, (hxz.trans hzc).le⟩ ⟨hz0, hzc.le⟩ hxz
    linarith
  · intro x hzx
    by_cases hxc : x ≤ c
    · have := hanti ⟨hz0, hzc.le⟩ ⟨hz0.trans hzx, hxc⟩ hzx
      linarith
    · exact hlt x (le_of_not_ge hxc)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
theorem claim_5_general : ∀ (r : ℚ) (s m : ℕ), 0 < r → 1 ≤ m →
    0 < ((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (m : ℝ) →
    ∃! x₀ : ℝ, 0 < x₀ ∧
      (((x₀ + (2 * (r : ℝ) + 1)) / x₀) ^ m *
        ((x₀ + (r : ℝ)) / (x₀ + (r : ℝ) + 1)) ^ (s + 1) = 1) ∧
      (∀ x : ℝ, 0 < x → x < x₀ → 1 <
        (((x + (2 * (r : ℝ) + 1)) / x) ^ m *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1))) ∧
      (∀ x : ℝ, x₀ < x →
        (((x + (2 * (r : ℝ) + 1)) / x) ^ m *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1)) < 1) ∧
      x₀ < ((r : ℝ) * ((r : ℝ) + 1) * (m : ℝ)) /
        (((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (m : ℝ)) := by
  intro r s m hr hm hd
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let a : ℝ := 2 * (r : ℝ) + 1
  let n : ℝ := (s : ℝ) + 1
  let d : ℝ := n - a * m
  let R : ℝ := (r : ℝ) * ((r : ℝ) + 1)
  let u : ℝ := R * m / d
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hd' : 0 < d := hd
  have hu : 0 < u := div_pos (mul_pos hR hmR) hd'
  have hud : d * u = R * m := by dsimp [u]; field_simp
  let q : ℝ → ℝ := fun x => d * x * (x + a) - a * m * R
  have hq0 : q 0 < 0 := by dsimp [q]; nlinarith [mul_pos (mul_pos ha hmR) hR]
  have hqu : 0 < q u := by
    dsimp [q]
    rw [hud]
    nlinarith [mul_pos (mul_pos hR hmR) hu]
  obtain ⟨c, hc, hqc⟩ := intermediate_value_Icc hu.le
    (show ContinuousOn q (Set.Icc 0 u) by dsimp [q]; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (q 0) (q u) from ⟨hq0.le, hqu.le⟩)
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 (by
    intro he
    rw [← he] at hqc
    linarith)
  have hcu : c < u := lt_of_le_of_ne hc.2 (by
    intro he
    rw [he] at hqc
    linarith)
  have hqdiff : ∀ x, q x - q c = d * (x - c) * (x + c + a) := by
    intro x
    dsimp [q]
    ring
  let f : ℝ → ℝ := fun x =>
    (m : ℝ) * (Real.log (x + a) - Real.log x) +
      n * (Real.log (x + (r : ℝ)) - Real.log (x + (r : ℝ) + 1))
  have hfder : ∀ x, 0 < x → HasDerivAt f
      (q x / (x * (x + a) * (x + (r : ℝ)) * (x + (r : ℝ) + 1))) x := by
    intro x hx
    have hxa : x + a ≠ 0 := ne_of_gt (add_pos hx ha)
    have hxr : x + (r : ℝ) ≠ 0 := ne_of_gt (add_pos hx hrR)
    have hxr1 : x + (r : ℝ) + 1 ≠ 0 := by positivity
    have hh := (((hasDerivAt_id x).add_const a).log hxa |>.sub
      ((hasDerivAt_id x).log hx.ne')).const_mul (m : ℝ)
    have hh' := ((((hasDerivAt_id x).add_const (r : ℝ)).log hxr).sub
      ((((hasDerivAt_id x).add_const (r : ℝ)).add_const 1).log hxr1)).const_mul n
    convert hh.add hh' using 1
    · rfl
    · dsimp only [id_eq]
      dsimp only [q, d]
      field_simp [hx.ne', hxa, hxr, hxr1]
      dsimp [a, R]
      ring
  have htop : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 1 + a / x) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (Filter.tendsto_id : Filter.Tendsto (fun x : ℝ => x) Filter.atTop Filter.atTop))
    have h2 : Filter.Tendsto (fun x : ℝ => 1 + 1 / (x + (r : ℝ))) Filter.atTop (nhds 1) := by
      have hi : Filter.Tendsto (fun x : ℝ => 1 / (x + (r : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_mono
          (fun x : ℝ => le_add_of_nonneg_right hrR.le) Filter.tendsto_id)
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hi
    have hh := (h1.log (by norm_num : (1 : ℝ) ≠ 0)).const_mul (m : ℝ)
    have hh' := (h2.log (by norm_num : (1 : ℝ) ≠ 0)).const_mul n
    have heq : f =ᶠ[Filter.atTop] (fun x : ℝ =>
        (m : ℝ) * Real.log (1 + a / x) - n * Real.log (1 + 1 / (x + (r : ℝ)))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hxa : x + a ≠ 0 := ne_of_gt (add_pos hx ha)
      have hxr : x + (r : ℝ) ≠ 0 := ne_of_gt (add_pos hx hrR)
      have hxr1 : x + (r : ℝ) + 1 ≠ 0 := by positivity
      have he1 : 1 + a / x = (x + a) / x := by field_simp
      have he2 : 1 + 1 / (x + (r : ℝ)) = (x + (r : ℝ) + 1) / (x + (r : ℝ)) := by field_simp
      rw [he1, he2, Real.log_div hxa hx.ne', Real.log_div hxr1 hxr]
      dsimp [f]
      ring
    have hhlim : Filter.Tendsto (fun x : ℝ =>
        (m : ℝ) * Real.log (1 + a / x) - n * Real.log (1 + 1 / (x + (r : ℝ))))
        Filter.atTop (nhds 0) := by simpa using hh.sub hh'
    exact hhlim.congr' heq.symm
  have hzero : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have ha0 : (0 : ℝ) + a ≠ 0 := by positivity
    have hr0 : (0 : ℝ) + (r : ℝ) ≠ 0 := by positivity
    have hr1 : (0 : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
    have hfinite : ContinuousAt (fun x : ℝ =>
        (m : ℝ) * Real.log (x + a) +
          n * (Real.log (x + (r : ℝ)) - Real.log (x + (r : ℝ) + 1))) 0 := by
      exact (((continuousAt_id.add_const a).log ha0).const_mul _).add
        ((((continuousAt_id.add_const (r : ℝ)).log hr0).sub
          (((continuousAt_id.add_const (r : ℝ)).add_const 1).log hr1)).const_mul n)
    have hh := Filter.Tendsto.mono_left hfinite.tendsto
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hh' := Real.tendsto_log_nhdsGT_zero.const_mul_atBot hmR
    have hh'' := hh.add_atTop (Filter.tendsto_neg_atBot_atTop.comp hh')
    convert hh'' using 1
    funext x
    dsimp [f]
    ring
  obtain ⟨z, hz0, hzc, hfz, hleft, hright⟩ := valley_existence f c hc0
    (fun x hx => (hfder x hx).differentiableAt)
    (by
      intro x hx hxc
      rw [(hfder x hx).deriv]
      apply div_neg_of_neg_of_pos
      · have he := hqdiff x
        rw [hqc, sub_zero] at he
        rw [he]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd' (sub_neg.mpr hxc)) (by linarith)
      · exact mul_pos (mul_pos (mul_pos hx (add_pos hx ha)) (add_pos hx hrR)) (by linarith))
    (by
      intro x hcx
      have hx : 0 < x := hc0.trans hcx
      rw [(hfder x hx).deriv]
      apply div_pos
      · have he := hqdiff x
        rw [hqc, sub_zero] at he
        rw [he]
        exact mul_pos (mul_pos hd' (sub_pos.mpr hcx)) (by linarith)
      · exact mul_pos (mul_pos (mul_pos hx (add_pos hx ha)) (add_pos hx hrR)) (by linarith))
    hzero htop
  let F : ℝ → ℝ := fun x => ((x + a) / x) ^ m *
    ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1)
  have hFpos : ∀ x, 0 < x → 0 < F x := by
    intro x hx
    dsimp [F]
    apply mul_pos <;> apply pow_pos <;> apply div_pos <;> positivity
  have hlog : ∀ x, 0 < x → Real.log (F x) = f x := by
    intro x hx
    have hp : 0 < (x + a) / x := div_pos (add_pos hx ha) hx
    have hp' : 0 < (x + (r : ℝ)) / (x + (r : ℝ) + 1) := by positivity
    dsimp [F, f]
    rw [Real.log_mul (pow_pos hp m).ne' (pow_pos hp' (s + 1)).ne',
      Real.log_pow, Real.log_pow,
      Real.log_div (by positivity) hx.ne', Real.log_div (by positivity) (by positivity)]
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  have hzF : F z = 1 := by
    have he : Real.log (F z) = Real.log 1 := by rw [hlog z hz0, hfz, Real.log_one]
    exact Real.log_injOn_pos (show F z ∈ Set.Ioi 0 from hFpos z hz0)
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) he
  have hl : ∀ x, 0 < x → x < z → 1 < F x := by
    intro x hx hxz
    exact (Real.log_pos_iff (hFpos x hx).le).mp (by rw [hlog x hx]; exact hleft x hx hxz)
  have hr' : ∀ x, z < x → F x < 1 := by
    intro x hzx
    have hx := hz0.trans hzx
    apply (Real.log_lt_log_iff (hFpos x hx) zero_lt_one).mp
    rw [Real.log_one, hlog x hx]
    exact hright x hzx
  refine ⟨z, ⟨hz0, hzF, hl, hr', hzc.trans hcu⟩, ?_⟩
  intro y hy
  change 0 < y ∧ F y = 1 ∧ _ at hy
  rcases lt_trichotomy y z with hyz | hyz | hyz
  · have := hl y hy.1 hyz
    linarith [hy.2.1]
  · exact hyz
  · have := hr' y hyz
    linarith [hy.2.1]

theorem prove_claim_5 : Audit.A6087.claim_5 := by
  intro r s B hr hN hd
  exact claim_5_general r s (Nat.card (Audit.A6087.fSet B)) hr hN hd

end Sub.S7229
