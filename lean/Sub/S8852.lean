import Mathlib
import Audit.A7552

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8852

open Set Filter Topology MeasureTheory
open Audit.A7552

private lemma ac_const {n : ℕ} (c : State n) (b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => c) 0 b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro E _ _
  simpa using hε

private lemma ac_comp_add {n : ℕ} {u : ℝ → State n} {t₁ b : ℝ}
    (ht₁ : 0 ≤ t₁) (hb : 0 < b)
    (hu : AbsolutelyContinuousOnInterval u 0 (t₁ + b)) :
    AbsolutelyContinuousOnInterval (fun s => u (t₁ + s)) 0 b := by
  rw [absolutelyContinuousOnInterval_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := hu ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E hmem hsum
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i => (t₁ + (E.2 i).1, t₁ + (E.2 i).2))
  have hmem' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin 0 (t₁ + b) := by
    refine ⟨?_, ?_⟩
    · intro i hi
      have h1 := (hmem.1 i hi).1
      have h2 := (hmem.1 i hi).2
      rw [uIcc_of_le hb.le] at h1 h2
      rw [uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
             ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    · intro i hi j hj hij
      have hdisj := hmem.2 hi hj hij
      rw [Function.onFun, Set.disjoint_left]
      intro z hz1 hz2
      have hz1' : z - t₁ ∈ uIoc (E.2 i).1 (E.2 i).2 := by
        simp only [E', mem_uIoc] at hz1 ⊢
        rcases hz1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      have hz2' : z - t₁ ∈ uIoc (E.2 j).1 (E.2 j).2 := by
        simp only [E', mem_uIoc] at hz2 ⊢
        rcases hz2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      exact Set.disjoint_left.mp hdisj hz1' hz2'
  have hsum' : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ := by
    convert hsum using 2 with i
    simp [E', dist_add_left]
  exact hE E' hmem' hsum'

private lemma traj_continuousOn {n : ℕ} {f : ℝ → State n → State n} {x : State n} {u : ℝ → State n}
    (hu : trajectory f x u) : ContinuousOn u (Ici 0) := by
  intro t ht
  have hb : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  have hcont : ContinuousOn u (Icc 0 (t + 1)) := by
    have := (hu.2.1 (t + 1) hb).continuousOn
    rwa [uIcc_of_le hb.le] at this
  have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    have h1 : Iio (t + 1) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
    exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) h1) (fun s hs => ⟨hs.1, hs.2.le⟩)
  exact (hcont.continuousWithinAt ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma zero_stays_zero {n : ℕ} {φ : Evolution n} (hauto : autonomous φ)
    (x : State n) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hz : φ x t₁ = 0) :
    ∀ t : ℝ, t₁ ≤ t → φ x t = 0 := by
  obtain ⟨f, hsol, hzero⟩ := hauto
  have htraj0 : trajectory (fun _ => f) 0 (fun _ => 0) := by
    refine ⟨rfl, fun b _ => ac_const 0 b, ?_⟩
    filter_upwards with t
    exact ⟨0, hasDerivAt_const t 0, (hzero 0).mpr rfl⟩
  have hφ0 : ∀ s : ℝ, 0 ≤ s → φ 0 s = 0 := fun s hs => ((hsol 0).2 _ htraj0 hs).symm
  have htraj_shift : trajectory (fun _ => f) 0 (fun s => φ x (t₁ + s)) := by
    refine ⟨by simpa using hz, ?_, ?_⟩
    · intro b hb
      exact ac_comp_add ht₁ hb ((hsol x).1.2.1 (t₁ + b) (by linarith))
    · have hae := (hsol x).1.2.2
      rw [ae_restrict_iff' measurableSet_Ioi] at hae ⊢
      rw [ae_iff] at hae ⊢
      have hsub : {s : ℝ | ¬ (s ∈ Ioi 0 →
            ∃ v, HasDerivAt (fun s => φ x (t₁ + s)) v s ∧ filippov f (φ x (t₁ + s)) v)} ⊆
          (fun s => t₁ + s) ⁻¹' {t : ℝ | ¬ (t ∈ Ioi 0 →
            ∃ v, HasDerivAt (φ x) v t ∧ filippov f (φ x t) v)} := by
        intro s hs hpos
        apply hs
        intro hspos
        obtain ⟨v, hdv, hfil⟩ := hpos (by change 0 < t₁ + s; linarith [mem_Ioi.mp hspos])
        refine ⟨v, ?_, hfil⟩
        have hcomp := hdv.scomp s ((hasDerivAt_id s).const_add t₁)
        rw [one_smul] at hcomp
        exact (hasDerivAt_iff_tendsto_slope.mpr (by
          simpa [Function.comp_def] using hasDerivAt_iff_tendsto_slope.mp hcomp))
      have hmeas0 : volume ((fun s => t₁ + s) ⁻¹' {t : ℝ | ¬ (t ∈ Ioi 0 →
          ∃ v, HasDerivAt (φ x) v t ∧ filippov f (φ x t) v)}) = 0 := by
        rw [measure_preimage_add]
        exact hae
      exact measure_mono_null hsub hmeas0
  intro t ht
  have h := (hsol 0).2 _ htraj_shift (sub_nonneg.mpr ht)
  simp only [add_sub_cancel] at h
  rw [h, hφ0 (t - t₁) (sub_nonneg.mpr ht)]

private lemma potential_nonneg {n : ℕ} {V : State n → ℝ} (hV : potential V) (x : State n) :
    0 ≤ V x := by
  by_cases hx : x = 0
  · simp [hx, hV.2.1]
  · exact (hV.2.2.1 x hx).le

private lemma potential_eq_zero_iff {n : ℕ} {V : State n → ℝ} (hV : potential V) (x : State n) :
    V x = 0 ↔ x = 0 := by
  constructor
  · intro hv
    by_contra hx
    linarith [hV.2.2.1 x hx]
  · intro hx; simp [hx, hV.2.1]

private lemma classOne_pos {κ : ℝ → ℝ} (hκ : classOne κ) {r : ℝ} (hr : 0 < r) : 0 < κ r := by
  have := hκ.2.1 (show (0 : ℝ) ∈ Ici 0 by simp) hr.le hr
  rwa [hκ.2.2.1] at this

private lemma lyap_continuousOn {n : ℕ} {φ : Evolution n} {κ : ℝ → ℝ} {V : State n → ℝ}
    {p : ℝ} (hauto : autonomous φ) (hκ : classOne κ) (hV : potential V) (hp : p < 1)
    (x : State n) :
    ContinuousOn (fun t => (κ (V (φ x t))) ^ (1 - p)) (Ici 0) := by
  obtain ⟨f, hsol, _⟩ := hauto
  have hφc : ContinuousOn (φ x) (Ici 0) := traj_continuousOn (hsol x).1
  have hVc : ContinuousOn (fun t => V (φ x t)) (Ici 0) := hV.1.comp_continuousOn hφc
  have hκc : ContinuousOn (fun t => κ (V (φ x t))) (Ici 0) :=
    hκ.1.comp hVc (fun t _ => potential_nonneg hV (φ x t))
  have hq : 0 < 1 - p := by linarith
  exact (Real.continuous_rpow_const hq.le).comp_continuousOn hκc

private lemma lyap_deriv_aux {n : ℕ} {φ : Evolution n} {κ : ℝ → ℝ} {V : State n → ℝ}
    {T p : ℝ} {cmp : ℝ → ℝ → Prop}
    (hκ : classOne κ) (hκd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ κ r) (hV : potential V)
    (hT : 0 < T) (hp1 : p < 1)
    (hdec : decay φ κ V T p (fun x => x ≠ 0) cmp)
    (x : State n) {t : ℝ} (ht : 0 < t) (hne : φ x t ≠ 0) :
    ∃ (c d : ℝ), 0 < c ∧
      HasDerivAt (fun s => (κ (V (φ x s))) ^ (1 - p)) (c * d) t ∧
      cmp d (-(1 / ((1 - p) * T)) * (κ (V (φ x t)) ^ p / deriv κ (V (φ x t)))) ∧
      c * (-(1 / ((1 - p) * T)) * (κ (V (φ x t)) ^ p / deriv κ (V (φ x t)))) = -(1 / T) := by
  set v := V (φ x t)
  have hv_pos : 0 < v := hV.2.2.1 (φ x t) hne
  have hκv_pos : 0 < κ v := classOne_pos hκ hv_pos
  have hq_pos : 0 < 1 - p := by linarith
  obtain ⟨hderiv_ne, d, hdv, hcmp⟩ := hdec x t ht hne
  have hκ_hd : HasDerivAt κ (deriv κ v) v := (hκd v hv_pos).hasDerivAt
  have hκ_nonneg : 0 ≤ deriv κ v := by
    have hslope := hκ_hd.tendsto_slope_zero_right
    apply ge_of_tendsto hslope
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [smul_eq_mul]
    have hvh_pos : 0 < v + h := by linarith [mem_Ioi.mp hh]
    exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp hh).le)
      (sub_nonneg.mpr (hκ.2.1.monotoneOn hv_pos.le hvh_pos.le (by linarith [mem_Ioi.mp hh])))
  have hκ_dpos : 0 < deriv κ v := lt_of_le_of_ne hκ_nonneg (Ne.symm hderiv_ne)
  have hcomp1 : HasDerivAt (fun s => κ (V (φ x s))) (deriv κ v * d) t := hκ_hd.comp t hdv
  have hcomp2 : HasDerivAt (fun s => (κ (V (φ x s))) ^ (1 - p))
      (((deriv κ v * d) * (1 - p) * κ v ^ (1 - p - 1))) t :=
    hcomp1.rpow_const (Or.inl hκv_pos.ne')
  let c := (1 - p) * κ v ^ (-p) * deriv κ v
  have hc_pos : 0 < c := by
    have hrp : 0 < κ v ^ (-p) := Real.rpow_pos_of_pos hκv_pos (-p)
    positivity
  refine ⟨c, d, hc_pos, ?_, hcmp, ?_⟩
  · have heq : 1 - p - 1 = -p := by ring
    rw [heq] at hcomp2
    convert hcomp2 using 1
    ring
  · have hmul_rpow : κ v ^ (-p) * κ v ^ p = 1 := by
      rw [← Real.rpow_add hκv_pos, neg_add_cancel, Real.rpow_zero]
    dsimp [c]
    have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
    have hT_ne : T ≠ 0 := hT.ne'
    have hd_ne : deriv κ v ≠ 0 := hκ_dpos.ne'
    field_simp [hq_ne, hT_ne, hd_ne]
    nlinarith [hmul_rpow]

private lemma lyap_bound_le {n : ℕ} {φ : Evolution n} {κ : ℝ → ℝ} {V : State n → ℝ}
    {T p : ℝ}
    (hauto : autonomous φ) (hκ : classOne κ) (hκd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ κ r)
    (hV : potential V) (hT : 0 < T) (hp1 : p < 1)
    (hdec : decay φ κ V T p (fun x => x ≠ 0) (· ≤ ·))
    (x : State n) {t : ℝ} (ht : 0 ≤ t) (hne : φ x t ≠ 0) :
    (κ (V (φ x t))) ^ (1 - p) + t / T ≤ (κ (V x)) ^ (1 - p) := by
  set u : ℝ → ℝ := fun s => (κ (V (φ x s))) ^ (1 - p)
  set h : ℝ → ℝ := fun s => u s + s / T
  have hcont : ContinuousOn h (Icc 0 t) :=
    ((lyap_continuousOn hauto hκ hV hp1 x).mono Icc_subset_Ici_self).add
      (continuous_id.div_const T).continuousOn
  have hderiv : ∀ s ∈ Ioo 0 t, ∃ d' : ℝ, HasDerivAt h d' s ∧ d' ≤ 0 := by
    intro s hs
    have hs_ne : φ x s ≠ 0 := by
      intro hsz
      exact hne (zero_stays_zero hauto x hs.1.le hsz t hs.2.le)
    obtain ⟨c, d, hc_pos, hdu, hcmp, heq⟩ := lyap_deriv_aux hκ hκd hV hT hp1 hdec x hs.1 hs_ne
    have hdh : HasDerivAt h (c * d + 1 / T) s := by
      have hid : HasDerivAt (fun r : ℝ => r / T) (1 / T) s := (hasDerivAt_id s).div_const T
      exact hdu.add hid
    refine ⟨c * d + 1 / T, hdh, ?_⟩
    have hle : c * d ≤ -(1 / T) := by
      calc c * d ≤ c * (-(1 / ((1 - p) * T)) * (κ (V (φ x s)) ^ p / deriv κ (V (φ x s)))) :=
            mul_le_mul_of_nonneg_left hcmp hc_pos.le
        _ = -(1 / T) := heq
    linarith
  have hanti : AntitoneOn h (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d', hdh, _⟩ := hderiv s hs
      exact hdh.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d', hdh, hle⟩ := hderiv s hs
      rwa [hdh.deriv]
  have hle : h t ≤ h 0 := hanti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  obtain ⟨f, hsol, _⟩ := hauto
  have hx0 : φ x 0 = x := (hsol x).1.1
  simpa [h, u, hx0] using hle

private lemma lyap_bound_eq {n : ℕ} {φ : Evolution n} {κ : ℝ → ℝ} {V : State n → ℝ}
    {T p : ℝ}
    (hauto : autonomous φ) (hκ : classOne κ) (hκd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ κ r)
    (hV : potential V) (hT : 0 < T) (hp1 : p < 1)
    (hdec : decay φ κ V T p (fun x => x ≠ 0) Eq)
    (x : State n) {t : ℝ} (ht : 0 ≤ t) (hne : ∀ s ∈ Ioo 0 t, φ x s ≠ 0) :
    (κ (V (φ x t))) ^ (1 - p) + t / T = (κ (V x)) ^ (1 - p) := by
  set u : ℝ → ℝ := fun s => (κ (V (φ x s))) ^ (1 - p)
  set h : ℝ → ℝ := fun s => u s + s / T
  have hcont : ContinuousOn h (Icc 0 t) :=
    ((lyap_continuousOn hauto hκ hV hp1 x).mono Icc_subset_Ici_self).add
      (continuous_id.div_const T).continuousOn
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt h 0 s := by
    intro s hs
    obtain ⟨c, d, _, hdu, hcmp, heq⟩ := lyap_deriv_aux hκ hκd hV hT hp1 hdec x hs.1 (hne s hs)
    have hcd : c * d = -(1 / T) := by rw [hcmp, heq]
    have hdh : HasDerivAt h (c * d + 1 / T) s := hdu.add ((hasDerivAt_id s).div_const T)
    simpa [hcd] using hdh
  have hanti : AntitoneOn h (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
    · intro s hs; rw [interior_Icc] at hs; exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs; rw [(hderiv s hs).deriv]
  have hmono : MonotoneOn h (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
    · intro s hs; rw [interior_Icc] at hs; exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs; rw [(hderiv s hs).deriv]
  have heq : h t = h 0 :=
    le_antisymm (hanti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht)
                (hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht)
  obtain ⟨f, hsol, _⟩ := hauto
  have hx0 : φ x 0 = x := (hsol x).1.1
  simpa [h, u, hx0] using heq

private lemma settledBy_of_decay {n : ℕ} {φ : Evolution n} {κ : ℝ → ℝ} {V : State n → ℝ}
    {T p : ℝ}
    (hauto : autonomous φ) (hκ : classOne κ) (hκd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ κ r)
    (hV : potential V) (hT : 0 < T) (hp1 : p < 1)
    (hdec : decay φ κ V T p (fun x => x ≠ 0) (· ≤ ·)) :
    settledBy φ T := by
  intro x t ht
  have hzT : φ x T = 0 := by
    by_contra hne
    have hle := lyap_bound_le hauto hκ hκd hV hT hp1 hdec x hT.le hne
    rw [div_self hT.ne'] at hle
    have hq : 0 < 1 - p := by linarith
    have huT_pos : 0 < (κ (V (φ x T))) ^ (1 - p) :=
      Real.rpow_pos_of_pos (classOne_pos hκ (hV.2.2.1 _ hne)) (1 - p)
    have hκx_lt : κ (V x) < 1 := (hκ.2.2.2.1 (potential_nonneg hV x)).2
    have hκx_nonneg : 0 ≤ κ (V x) := (hκ.2.2.2.1 (potential_nonneg hV x)).1
    have hux_lt : (κ (V x)) ^ (1 - p) < 1 := by
      have h1 : (κ (V x)) ^ (1 - p) < (1 : ℝ) ^ (1 - p) :=
        Real.rpow_lt_rpow hκx_nonneg hκx_lt hq
      simpa using h1
    linarith
  exact zero_stays_zero hauto x hT.le hzT t ht

private lemma potential_noninc {n : ℕ} {φ : Evolution n} {κ : ℝ → ℝ} {V : State n → ℝ}
    {T p : ℝ}
    (hauto : autonomous φ) (hκ : classOne κ) (hκd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ κ r)
    (hV : potential V) (hT : 0 < T) (hp1 : p < 1)
    (hdec : decay φ κ V T p (fun x => x ≠ 0) (· ≤ ·))
    (x : State n) {t : ℝ} (ht : 0 ≤ t) :
    V (φ x t) ≤ V x := by
  by_cases hne : φ x t = 0
  · simp [hne, hV.2.1, potential_nonneg hV x]
  · have hle := lyap_bound_le hauto hκ hκd hV hT hp1 hdec x ht hne
    have hule : (κ (V (φ x t))) ^ (1 - p) ≤ (κ (V x)) ^ (1 - p) := by
      have : 0 ≤ t / T := div_nonneg ht hT.le
      linarith
    have hq : 0 < 1 - p := by linarith
    by_contra hlt
    push Not at hlt
    have hκ_lt : κ (V x) < κ (V (φ x t)) :=
      hκ.2.1 (potential_nonneg hV x) (potential_nonneg hV (φ x t)) hlt
    have hκx_nonneg : 0 ≤ κ (V x) := (hκ.2.2.2.1 (potential_nonneg hV x)).1
    have hu_lt : (κ (V x)) ^ (1 - p) < (κ (V (φ x t))) ^ (1 - p) :=
      Real.rpow_lt_rpow hκx_nonneg hκ_lt hq
    linarith

private lemma stableZero_of_potential_noninc {n : ℕ} (hn : 0 < n)
    {φ : Evolution n} {V : State n → ℝ} (hV : potential V)
    (hnoninc : ∀ x, ∀ t : ℝ, 0 ≤ t → V (φ x t) ≤ V x) :
    stableZero φ := by
  intro ε hε
  let e₀ : State n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : State n := ε • e₀
  have hx₀_norm : ‖x₀‖ = ε := by simp [x₀, he₀, norm_smul, abs_of_pos hε]
  have hx₀_ne : x₀ ≠ 0 := by intro h; rw [h, norm_zero] at hx₀_norm; linarith
  have hVx₀_pos : 0 < V x₀ := hV.2.2.1 x₀ hx₀_ne
  obtain ⟨R, _, hR⟩ := hV.2.2.2 (V x₀)
  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ y : State n, ε ≤ ‖y‖ → m ≤ V y := by
    by_cases hεR : ε ≤ R
    · let K : Set (State n) := Metric.closedBall 0 R ∩ {y | ε ≤ ‖y‖}
      have hK_closed : IsClosed K :=
        Metric.isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)
      have hK_compact : IsCompact K :=
        (isCompact_closedBall (0 : State n) R).of_isClosed_subset hK_closed inter_subset_left
      have hK_ne : K.Nonempty := ⟨x₀, by simp [K, Metric.mem_closedBall, dist_zero_right, hx₀_norm, hεR]⟩
      obtain ⟨y₀, hy₀K, hy₀min⟩ := hK_compact.exists_isMinOn hK_ne hV.1.continuousOn
      have hy₀_ne : y₀ ≠ 0 := by
        intro h; have := hy₀K.2; simp [h] at this; linarith
      refine ⟨min (V y₀) (V x₀), lt_min (hV.2.2.1 y₀ hy₀_ne) hVx₀_pos, ?_⟩
      intro y hy
      by_cases hyR : ‖y‖ ≤ R
      · exact le_trans (min_le_left _ _) (hy₀min ⟨by simp [Metric.mem_closedBall, dist_zero_right, hyR], hy⟩)
      · exact le_trans (min_le_right _ _) (hR y (le_of_not_ge hyR))
    · refine ⟨V x₀, hVx₀_pos, ?_⟩
      intro y hy
      exact hR y (by linarith)
  obtain ⟨m, hm_pos, hm⟩ := hmin
  have hcont0 : ContinuousAt V 0 := hV.1.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 m hm_pos
  refine ⟨δ, hδ_pos, ?_⟩
  intro x hx t ht
  have hVx_lt : V x < m := by
    have h := hδ (by simpa [dist_zero_right] using hx)
    rw [hV.2.1, Real.dist_eq, sub_zero, abs_of_nonneg (potential_nonneg hV x)] at h
    exact h
  have hV_lt : V (φ x t) < m := lt_of_le_of_lt (hnoninc x t ht) hVx_lt
  by_contra hge
  push Not at hge
  linarith [hm (φ x t) hge]

private lemma settling_eq_of_decay_eq {n : ℕ} {φ : Evolution n} {κ : ℝ → ℝ} {V : State n → ℝ}
    {T p : ℝ}
    (hauto : autonomous φ) (hκ : classOne κ) (hκd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ κ r)
    (hV : potential V) (hT : 0 < T) (hp1 : p < 1)
    (hdec : decay φ κ V T p (fun x => x ≠ 0) Eq)
    (x : State n) :
    settling φ x = T * (κ (V x)) ^ (1 - p) := by
  have hdec_le : decay φ κ V T p (fun x => x ≠ 0) (· ≤ ·) := by
    intro y t ht hy
    obtain ⟨h1, d, h2, h3⟩ := hdec y t ht hy
    exact ⟨h1, d, h2, h3.le⟩
  have hset : settledBy φ T := settledBy_of_decay hauto hκ hκd hV hT hp1 hdec_le
  set A : Set ℝ := {s : ℝ | 0 ≤ s ∧ ∀ t ≥ s, φ x t = 0}
  have hA_ne : A.Nonempty := ⟨T, hT.le, hset x⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ hs => hs.1⟩
  set t₀ : ℝ := settling φ x
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hA_ne (fun _ hs => hs.1)
  have hz_t₀ : φ x t₀ = 0 := by
    by_contra hne
    obtain ⟨f, hsol, _⟩ := hauto
    have hcont : ContinuousWithinAt (φ x) (Ici 0) t₀ := (traj_continuousOn (hsol x).1) t₀ ht₀_nonneg
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont ‖φ x t₀‖ (norm_pos_iff.mpr hne)
    obtain ⟨s', hs'A, hs'_lt⟩ := exists_lt_of_csInf_lt hA_ne (by linarith : t₀ < t₀ + δ)
    set s := max s' t₀
    have hs_z : φ x s = 0 := hs'A.2 s (le_max_left _ _)
    have hs_dist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
      have : s < t₀ + δ := max_lt hs'_lt (by linarith)
      linarith
    have hclose := hδ (le_trans ht₀_nonneg (le_max_right _ _)) hs_dist
    rw [hs_z, dist_zero_left] at hclose
    linarith
  have hne_before : ∀ s ∈ Ioo 0 t₀, φ x s ≠ 0 := by
    intro s hs hsz
    have hsA : s ∈ A := ⟨hs.1.le, zero_stays_zero hauto x hs.1.le hsz⟩
    have hle : t₀ ≤ s := csInf_le hA_bdd hsA
    linarith [hs.2]
  have hbal := lyap_bound_eq hauto hκ hκd hV hT hp1 hdec x ht₀_nonneg hne_before
  have hu0 : (κ (V (φ x t₀))) ^ (1 - p) = 0 := by
    rw [hz_t₀, hV.2.1, hκ.2.2.1, Real.zero_rpow (by linarith)]
  rw [hu0, zero_add] at hbal
  have : t₀ = T * (κ (V x)) ^ (1 - p) := by
    field_simp [hT.ne'] at hbal
    linarith
  exact this

theorem solution : Audit.A7552.claim_5 := by
  intro n l hn φ κ V hauto hκ hκd hV hfam
  constructor
  · intro T hT
    obtain ⟨ρ, p, _, hp1, hdec⟩ := hfam T hT
    refine ⟨ρ, ?_, settledBy_of_decay (hauto ρ) hκ hκd hV hT hp1 hdec⟩
    exact stableZero_of_potential_noninc hn hV
      (fun x t ht => potential_noninc (hauto ρ) hκ hκd hV hT hp1 hdec x ht)
  · intro T ρ p hT _ hp1 hdec
    have hdec_le : decay (φ ρ) κ V T p (fun x => x ≠ 0) (· ≤ ·) := by
      intro x t ht hx
      obtain ⟨h1, d, h2, h3⟩ := hdec x t ht hx
      exact ⟨h1, d, h2, h3.le⟩
    have hset : settledBy (φ ρ) T := settledBy_of_decay (hauto ρ) hκ hκd hV hT hp1 hdec_le
    refine ⟨hset, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨hT.le, hset x⟩
    · intro M hM
      by_contra hlt
      push Not at hlt
      have hq : 0 < 1 - p := by linarith
      have htend : Tendsto (fun r => (κ r) ^ (1 - p)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun r => (κ r) ^ (1 - p)) atTop (𝓝 ((1 : ℝ) ^ (1 - p))) :=
          (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp hκ.2.2.2.2
        simpa using h1
      have hMT : M / T < 1 := (div_lt_one hT).mpr hlt
      have hev : ∀ᶠ r in atTop, M / T < (κ r) ^ (1 - p) :=
        htend.eventually (Ioi_mem_nhds hMT)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨b, hb⟩ := hev
      obtain ⟨R, hR_pos, hR⟩ := hV.2.2.2 (max b 1)
      let e₀ : State n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
      let x : State n := R • e₀
      have hx_norm : ‖x‖ = R := by simp [x, e₀, norm_smul, abs_of_pos hR_pos]
      have hVx_ge : max b 1 ≤ V x := hR x hx_norm.ge
      have hκ_gt : M / T < (κ (V x)) ^ (1 - p) := hb (V x) (le_trans (le_max_left b 1) hVx_ge)
      have hsett : settling (φ ρ) x = T * (κ (V x)) ^ (1 - p) :=
        settling_eq_of_decay_eq (hauto ρ) hκ hκd hV hT hp1 hdec x
      have hle_M : settling (φ ρ) x ≤ M := hM ⟨x, rfl⟩
      rw [hsett] at hle_M
      have : M < T * (κ (V x)) ^ (1 - p) := by
        calc M = T * (M / T) := by field_simp [hT.ne']
          _ < T * (κ (V x)) ^ (1 - p) := mul_lt_mul_of_pos_left hκ_gt hT
      linarith

end Sub.S8852
