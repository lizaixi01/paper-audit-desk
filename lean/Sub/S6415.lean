import Mathlib
import Audit.A2568

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6415

open Audit.A2568
open Matrix
open scoped BigOperators Classical ComplexOrder

private lemma finset_continuousOn_sum {α : Type*} {s : Finset α} {t : Set ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, ContinuousOn (f a) t) : ContinuousOn (fun x => ∑ a ∈ s, f a x) t := by
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma finset_tendsto_sum {α β : Type*} {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter β} {s : Finset α} {f : α → β → E} {c : α → E}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (c a))) :
    Filter.Tendsto (fun x => ∑ a ∈ s, f a x) l (nhds (∑ a ∈ s, c a)) := by
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma multiset_prod_ne_zero {R : Type*} [CommRing R] [IsDomain R] {s : Multiset R}
    (h : ∀ x ∈ s, x ≠ 0) : s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (h a (Multiset.mem_cons_self a s)) (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

private lemma poly_eval₂_ofReal (P : Polynomial ℝ) (s : ℝ) :
    P.eval₂ Complex.ofRealHom (s : ℂ) = ((Polynomial.eval s P : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma hasDerivAt_finset_prod {ι : Type*} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [DecidableEq ι] (u : Finset ι) (f : ι → 𝕜 → 𝕜) (f' : ι → 𝕜) (x : 𝕜)
    (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∏ i ∈ u, f i y) (∑ i ∈ u, (∏ j ∈ u.erase i, f j x) * f' i) x := by
  induction u using Finset.induction with
  | empty => simpa using hasDerivAt_const x (1 : 𝕜)
  | @insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; rw [Finset.prod_insert ha]
    rw [heq]
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hai : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai, Finset.prod_insert (by simp [ha])]
    ring

-- ============================================================
-- Part 1: Pairwise & Multi-Polynomial Interlacing from Convex Real-Rootedness
-- ============================================================

private noncomputable def upperPhase (a : ℝ) (z : ℂ) : ℝ :=
  Real.pi / 2 - Real.arctan ((z.re - a) / z.im)

private lemma upperPhase_pos (a : ℝ) (z : ℂ) : 0 < upperPhase a z := by
  unfold upperPhase
  linarith [Real.arctan_lt_pi_div_two ((z.re - a) / z.im)]

private lemma upperPhase_lt_pi (a : ℝ) (z : ℂ) : upperPhase a z < Real.pi := by
  unfold upperPhase
  linarith [Real.neg_pi_div_two_lt_arctan ((z.re - a) / z.im)]

private lemma sub_real_eq_polar (a : ℝ) (z : ℂ) (hz : 0 < z.im) :
    z - (a : ℂ) =
      ((Real.sqrt ((z.re - a) ^ 2 + z.im ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (upperPhase a z : ℂ)) := by
  set x : ℝ := z.re - a
  set y : ℝ := z.im
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + (x / y) ^ 2) = r / y := by
    rw [show 1 + (x / y) ^ 2 = (x ^ 2 + y ^ 2) / y ^ 2 by field_simp [hz.ne']; ring]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hz.le]
  have hzim : z.im ≠ 0 := hz.ne'
  have hcos : Real.cos (upperPhase a z) = x / r := by
    unfold upperPhase
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hsq]
    dsimp [x, y]; field_simp [hzim, hr_pos.ne']
  have hsin : Real.sin (upperPhase a z) = y / r := by
    unfold upperPhase
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hsq]
    dsimp [x, y]; field_simp [hzim, hr_pos.ne']
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.add_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
    dsimp [x]; field_simp [hr_pos.ne']
  · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im, Complex.add_im,
      Complex.add_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      mul_zero, zero_mul, zero_add, add_zero, mul_one]
    dsimp [y]; field_simp [hr_pos.ne']

private lemma upperPhase_tendsto_atTop (a x₀ : ℝ) :
    Filter.Tendsto (fun y : ℝ => upperPhase a ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop (nhds (Real.pi / 2)) := by
  have hre_im : ∀ y : ℝ,
      (((x₀ : ℂ) + (y : ℂ) * Complex.I).re - a) / ((x₀ : ℂ) + (y : ℂ) * Complex.I).im =
        (x₀ - a) / y := by
    intro y; simp
  unfold upperPhase
  simp_rw [hre_im]
  have hdiv : Filter.Tendsto (fun y : ℝ => (x₀ - a) / y) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have harc : Filter.Tendsto (fun y : ℝ => Real.arctan ((x₀ - a) / y)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.arctan_zero] using (Real.continuous_arctan.tendsto 0).comp hdiv
  simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub harc

private lemma upperPhase_tendsto_zero_right_of_lt {a x₀ : ℝ} (h : a < x₀) :
    Filter.Tendsto (fun y : ℝ => upperPhase a ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hre_im : ∀ y : ℝ,
      (((x₀ : ℂ) + (y : ℂ) * Complex.I).re - a) / ((x₀ : ℂ) + (y : ℂ) * Complex.I).im =
        (x₀ - a) / y := by
    intro y; simp
  unfold upperPhase
  simp_rw [hre_im]
  have hinv : Filter.Tendsto (fun y : ℝ => y⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hdiv : Filter.Tendsto (fun y : ℝ => (x₀ - a) / y) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simp_rw [div_eq_mul_inv]
    exact Filter.Tendsto.const_mul_atTop (sub_pos.mpr h) hinv
  have harc : Filter.Tendsto (fun y : ℝ => Real.arctan ((x₀ - a) / y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub harc

private lemma upperPhase_tendsto_zero_right_of_gt {a x₀ : ℝ} (h : x₀ < a) :
    Filter.Tendsto (fun y : ℝ => upperPhase a ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
  have hre_im : ∀ y : ℝ,
      (((x₀ : ℂ) + (y : ℂ) * Complex.I).re - a) / ((x₀ : ℂ) + (y : ℂ) * Complex.I).im =
        -((a - x₀) / y) := by
    intro y; simp; ring
  unfold upperPhase
  simp_rw [hre_im, Real.arctan_neg, sub_neg_eq_add]
  have hinv : Filter.Tendsto (fun y : ℝ => y⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hdiv : Filter.Tendsto (fun y : ℝ => (a - x₀) / y) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simp_rw [div_eq_mul_inv]
    exact Filter.Tendsto.const_mul_atTop (sub_pos.mpr h) hinv
  have harc : Filter.Tendsto (fun y : ℝ => Real.arctan ((a - x₀) / y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  have hsum := (tendsto_const_nhds (x := Real.pi / 2)).add harc
  simpa [add_halves] using hsum

private lemma factored_ne_zero_of_im_pos {d : ℕ} {f : CR} {a : Fin d → ℝ}
    (hf : factored f a) {z : ℂ} (hz : 0 < z.im) : f z ≠ 0 := by
  rcases hf with ⟨_, k, hk, hfeq⟩
  rw [hfeq]
  apply mul_ne_zero (by exact_mod_cast hk.ne')
  rw [Finset.prod_ne_zero_iff]
  intro i _ h0
  have him := congrArg Complex.im h0
  simp at him
  linarith

private lemma pair_interlacing_of_convex_factored {n : ℕ} {f g : CR}
    {a b : Fin (n + 1) → ℝ} (hf : factored f a) (hg : factored g b)
    (hconv : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ c : Fin (n + 1) → ℝ, factored (fun z => ((1 - t : ℝ) : ℂ) * f z + (t : ℂ) * g z) c) :
    ∀ j : Fin n, b (Fin.castSucc j) ≤ a (Fin.succ j) := by
  intro j
  by_contra hlt
  push Not at hlt
  let S : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
  have hinf : (Set.Ioo (a (Fin.succ j)) (b (Fin.castSucc j))).Infinite := Set.Ioo_infinite hlt
  obtain ⟨x₀, hx₀_Ioo, hx₀_notS⟩ := (hinf.sdiff S.finite_toSet).nonempty
  have hx₀_ne_a : ∀ k, x₀ ≠ a k := by
    intro k hk
    exact hx₀_notS (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ k))) |> fun hm => hk ▸ hm)
  have hx₀_ne_b : ∀ k, x₀ ≠ b k := by
    intro k hk
    exact hx₀_notS (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ k))) |> fun hm => hk ▸ hm)
  let Φ : ℂ → ℝ := fun z => ∑ k : Fin (n + 1), (upperPhase (a k) z - upperPhase (b k) z)
  have hΦ_ne : ∀ z : ℂ, 0 < z.im → Φ z ≠ Real.pi ∧ Φ z ≠ -Real.pi := by
    intro z hz
    rcases hf with ⟨_, kf, hkf, hfeq⟩
    rcases hg with ⟨_, kg, hkg, hgeq⟩
    let rf : ℝ := kf * ∏ k : Fin (n + 1), Real.sqrt ((z.re - a k) ^ 2 + z.im ^ 2)
    let rg : ℝ := kg * ∏ k : Fin (n + 1), Real.sqrt ((z.re - b k) ^ 2 + z.im ^ 2)
    have hrf : 0 < rf := mul_pos hkf (Finset.prod_pos (fun k _ => Real.sqrt_pos.mpr (by positivity)))
    have hrg : 0 < rg := mul_pos hkg (Finset.prod_pos (fun k _ => Real.sqrt_pos.mpr (by positivity)))
    have hf_pol : f z = (rf : ℂ) * Complex.exp (Complex.I * ((∑ k, upperPhase (a k) z : ℝ) : ℂ)) := by
      rw [hfeq]
      have hprod : (∏ k : Fin (n + 1), (z - (a k : ℂ))) =
          ((∏ k : Fin (n + 1), Real.sqrt ((z.re - a k) ^ 2 + z.im ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ k, upperPhase (a k) z : ℝ) : ℂ)) := by
        simp_rw [sub_real_eq_polar _ z hz, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
          ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
      rw [hprod, show (rf : ℂ) = (kf : ℂ) * ((∏ k, Real.sqrt ((z.re - a k) ^ 2 + z.im ^ 2) : ℝ) : ℂ) by
        simp [rf], mul_assoc]
    have hg_pol : g z = (rg : ℂ) * Complex.exp (Complex.I * ((∑ k, upperPhase (b k) z : ℝ) : ℂ)) := by
      rw [hgeq]
      have hprod : (∏ k : Fin (n + 1), (z - (b k : ℂ))) =
          ((∏ k : Fin (n + 1), Real.sqrt ((z.re - b k) ^ 2 + z.im ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ k, upperPhase (b k) z : ℝ) : ℂ)) := by
        simp_rw [sub_real_eq_polar _ z hz, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
          ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
      rw [hprod, show (rg : ℂ) = (kg : ℂ) * ((∏ k, Real.sqrt ((z.re - b k) ^ 2 + z.im ^ 2) : ℝ) : ℂ) by
        simp [rg], mul_assoc]
    have hkill : Complex.exp (Complex.I * (Φ z : ℂ)) = -1 → False := by
      intro hexp
      let t : ℝ := rf / (rf + rg)
      have ht0 : 0 < t := div_pos hrf (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      obtain ⟨c, hc⟩ := hconv t ht0 ht1
      have hne := factored_ne_zero_of_im_pos hc hz
      apply hne
      have hrel : Complex.exp (Complex.I * ((∑ k, upperPhase (a k) z : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * ((∑ k, upperPhase (b k) z : ℝ) : ℂ)) := by
        have hsum_eq : (∑ k, upperPhase (a k) z) = Φ z + ∑ k, upperPhase (b k) z := by
          dsimp [Φ]; rw [Finset.sum_sub_distrib]; ring
        rw [hsum_eq, Complex.ofReal_add, mul_add, Complex.exp_add, hexp, neg_one_mul]
      rw [hf_pol, hg_pol, hrel]
      have h1t : (1 - t : ℝ) * rf = t * rg := by
        dsimp [t]; field_simp [show rf + rg ≠ 0 by linarith]; ring
      have h1tC : ((1 - t : ℝ) : ℂ) * (rf : ℂ) = (t : ℂ) * (rg : ℂ) := by exact_mod_cast h1t
      linear_combination -Complex.exp (Complex.I * ((∑ k, upperPhase (b k) z : ℝ) : ℂ)) * h1tC
    constructor
    · intro hpi
      apply hkill
      rw [hpi, mul_comm, Complex.exp_pi_mul_I]
    · intro hmpi
      apply hkill
      rw [hmpi, Complex.ofReal_neg, mul_neg, mul_comm, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  let ψ : ℝ → ℝ := fun y => Φ ((x₀ : ℂ) + (y : ℂ) * Complex.I)
  have hψ_cont : ContinuousOn ψ (Set.Ioi 0) := by
    have hterm : ∀ k : Fin (n + 1), ContinuousOn
        (fun y : ℝ => upperPhase (a k) ((x₀ : ℂ) + (y : ℂ) * Complex.I) -
          upperPhase (b k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) (Set.Ioi 0) := by
      intro k
      have heq : (fun y : ℝ => upperPhase (a k) ((x₀ : ℂ) + (y : ℂ) * Complex.I) -
          upperPhase (b k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) =
          (fun y : ℝ => (Real.pi / 2 - Real.arctan ((x₀ - a k) / y)) -
            (Real.pi / 2 - Real.arctan ((x₀ - b k) / y))) := by
        funext y; simp [upperPhase]
      rw [heq]
      refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_const.sub (Real.continuous_arctan.comp_continuousOn
          (continuousOn_const.div continuousOn_id (fun y hy => ne_of_gt hy)))
      · exact continuousOn_const.sub (Real.continuous_arctan.comp_continuousOn
          (continuousOn_const.div continuousOn_id (fun y hy => ne_of_gt hy)))
    exact finset_continuousOn_sum (fun k _ => hterm k)
  have hψ_top : Filter.Tendsto ψ Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k : Fin (n + 1), (Real.pi / 2 - Real.pi / 2) := by simp
    rw [h0]
    exact finset_tendsto_sum (fun k _ =>
      (upperPhase_tendsto_atTop (a k) x₀).sub (upperPhase_tendsto_atTop (b k) x₀))
  have hψ_lt_pi : ∀ y : ℝ, 0 < y → ψ y < Real.pi := by
    intro y hy
    by_contra hge
    push Not at hge
    have hev := (hψ_top.eventually (gt_mem_nhds (show (0 : ℝ) < Real.pi by positivity))).and
      (Filter.eventually_ge_atTop y)
    obtain ⟨Y, hY_lt, hY_ge⟩ := hev.exists
    have hsub : Set.Icc y Y ⊆ Set.Ioi 0 := fun s hs => lt_of_lt_of_le hy hs.1
    have hmem : Real.pi ∈ Set.Icc (ψ Y) (ψ y) := ⟨hY_lt.le, hge⟩
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' hY_ge (hψ_cont.mono hsub) hmem
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hy hs₀_mem.1
    exact (hΦ_ne ((x₀ : ℂ) + (s₀ : ℂ) * Complex.I) (by simpa using hs₀_pos)).1 hs₀_eq
  let Sa := Finset.univ.filter (fun k : Fin (n + 1) => a k < x₀)
  let Sb := Finset.univ.filter (fun k : Fin (n + 1) => b k < x₀)
  have hψ_zero : Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((Sb.card : ℝ) - (Sa.card : ℝ)) * Real.pi)) := by
    have hlim_a : Filter.Tendsto (fun y : ℝ => ∑ k : Fin (n + 1), upperPhase (a k) ((x₀ : ℂ) + (y : ℂ) * Complex.I))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ k : Fin (n + 1), if a k < x₀ then (0 : ℝ) else Real.pi)) := by
      apply finset_tendsto_sum
      intro k _
      by_cases hk : a k < x₀
      · simp only [hk, ↓reduceIte]
        exact upperPhase_tendsto_zero_right_of_lt hk
      · simp only [hk, ↓reduceIte]
        have hgt : x₀ < a k := lt_of_le_of_ne (not_lt.mp hk) (hx₀_ne_a k)
        exact upperPhase_tendsto_zero_right_of_gt hgt
    have hlim_b : Filter.Tendsto (fun y : ℝ => ∑ k : Fin (n + 1), upperPhase (b k) ((x₀ : ℂ) + (y : ℂ) * Complex.I))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ k : Fin (n + 1), if b k < x₀ then (0 : ℝ) else Real.pi)) := by
      apply finset_tendsto_sum
      intro k _
      by_cases hk : b k < x₀
      · simp only [hk, ↓reduceIte]
        exact upperPhase_tendsto_zero_right_of_lt hk
      · simp only [hk, ↓reduceIte]
        have hgt : x₀ < b k := lt_of_le_of_ne (not_lt.mp hk) (hx₀_ne_b k)
        exact upperPhase_tendsto_zero_right_of_gt hgt
    have hψ_eq : ψ = fun y : ℝ =>
        (∑ k : Fin (n + 1), upperPhase (a k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) -
        (∑ k : Fin (n + 1), upperPhase (b k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) := by
      funext y; dsimp [ψ, Φ]; rw [Finset.sum_sub_distrib]
    rw [hψ_eq]
    have hdiff_eq :
        (∑ k : Fin (n + 1), if a k < x₀ then (0 : ℝ) else Real.pi) -
        (∑ k : Fin (n + 1), if b k < x₀ then (0 : ℝ) else Real.pi) =
        ((Sb.card : ℝ) - (Sa.card : ℝ)) * Real.pi := by
      have ha_eval : (∑ k : Fin (n + 1), if a k < x₀ then (0 : ℝ) else Real.pi) =
          (((n + 1 : ℕ) : ℝ) - (Sa.card : ℝ)) * Real.pi := by
        have h1 : (∑ k : Fin (n + 1), if a k < x₀ then (0 : ℝ) else Real.pi) =
            ((Finset.univ.filter (fun k : Fin (n + 1) => ¬ a k < x₀)).card : ℝ) * Real.pi := by
          simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        rw [h1]
        have hc : (Finset.univ.filter (fun k : Fin (n + 1) => ¬ a k < x₀)).card + Sa.card = n + 1 := by
          have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
            (fun k => a k < x₀) (fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
          dsimp [Sa]; omega
        have hcR : ((Finset.univ.filter (fun k : Fin (n + 1) => ¬ a k < x₀)).card : ℝ) =
            ((n + 1 : ℕ) : ℝ) - (Sa.card : ℝ) := by
          have h2 : (((Finset.univ.filter (fun k : Fin (n + 1) => ¬ a k < x₀)).card : ℝ) + (Sa.card : ℝ)) =
              ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hc
          linarith
        rw [hcR]
      have hb_eval : (∑ k : Fin (n + 1), if b k < x₀ then (0 : ℝ) else Real.pi) =
          (((n + 1 : ℕ) : ℝ) - (Sb.card : ℝ)) * Real.pi := by
        have h1 : (∑ k : Fin (n + 1), if b k < x₀ then (0 : ℝ) else Real.pi) =
            ((Finset.univ.filter (fun k : Fin (n + 1) => ¬ b k < x₀)).card : ℝ) * Real.pi := by
          simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        rw [h1]
        have hc : (Finset.univ.filter (fun k : Fin (n + 1) => ¬ b k < x₀)).card + Sb.card = n + 1 := by
          have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
            (fun k => b k < x₀) (fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
          dsimp [Sb]; omega
        have hcR : ((Finset.univ.filter (fun k : Fin (n + 1) => ¬ b k < x₀)).card : ℝ) =
            ((n + 1 : ℕ) : ℝ) - (Sb.card : ℝ) := by
          have h2 : (((Finset.univ.filter (fun k : Fin (n + 1) => ¬ b k < x₀)).card : ℝ) + (Sb.card : ℝ)) =
              ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hc
          linarith
        rw [hcR]
      rw [ha_eval, hb_eval]; ring
    rw [← hdiff_eq]
    exact hlim_a.sub hlim_b
  have hlim_le : ((Sb.card : ℝ) - (Sa.card : ℝ)) * Real.pi ≤ Real.pi := by
    apply le_of_tendsto hψ_zero
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hψ_lt_pi y hy).le
  -- Wait: here a (j.succ) < x₀ < b (j.castSucc), so Sa.card ≥ j.val + 2 and Sb.card ≤ j.val!
  -- Thus let us check the sign: we want -π < ψ y, so let us also bound -π ≤ limit!
  have hψ_gt_mpi : ∀ y : ℝ, 0 < y → -Real.pi < ψ y := by
    intro y hy
    by_contra hle
    push Not at hle
    have hev := (hψ_top.eventually (lt_mem_nhds (show -Real.pi < 0 by linarith [Real.pi_pos]))).and
      (Filter.eventually_ge_atTop y)
    obtain ⟨Y, hY_gt, hY_ge⟩ := hev.exists
    have hsub : Set.Icc y Y ⊆ Set.Ioi 0 := fun s hs => lt_of_lt_of_le hy hs.1
    have hmem : -Real.pi ∈ Set.Icc (ψ y) (ψ Y) := ⟨hle, hY_gt.le⟩
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc hY_ge (hψ_cont.mono hsub) hmem
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hy hs₀_mem.1
    exact (hΦ_ne ((x₀ : ℂ) + (s₀ : ℂ) * Complex.I) (by simpa using hs₀_pos)).2 hs₀_eq
  have hlim_ge : -Real.pi ≤ ((Sb.card : ℝ) - (Sa.card : ℝ)) * Real.pi := by
    apply ge_of_tendsto hψ_zero
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hψ_gt_mpi y hy).le
  have hSa_ge : j.val + 2 ≤ Sa.card := by
    have hsub : Finset.univ.filter (fun k : Fin (n + 1) => k.val ≤ j.val + 1) ⊆ Sa := by
      intro k hk
      simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hk_le : k ≤ j.succ := Fin.le_def.mpr (by simpa using hk)
      exact lt_of_le_of_lt (hf.1 hk_le) hx₀_Ioo.1
    have hcard_eq : (Finset.univ.filter (fun k : Fin (n + 1) => k.val ≤ j.val + 1)).card = j.val + 2 := by
      have hbij : (Finset.univ.filter (fun k : Fin (n + 1) => k.val ≤ j.val + 1)).card =
          (Finset.range (j.val + 2)).card := by
        apply Finset.card_bij (fun k _ => k.val)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr (by omega)
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro m hm
          have hm' := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
      rw [hbij, Finset.card_range]
    rw [← hcard_eq]
    exact Finset.card_le_card hsub
  have hSb_le : Sb.card ≤ j.val := by
    have hsub : Sb ⊆ Finset.univ.filter (fun k : Fin (n + 1) => k.val < j.val) := by
      intro k hk
      simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      have hle : j.castSucc ≤ k := Fin.le_def.mpr (by simp; omega)
      have := lt_of_lt_of_le hx₀_Ioo.2 (hg.1 hle)
      linarith
    have hcard_eq : (Finset.univ.filter (fun k : Fin (n + 1) => k.val < j.val)).card = j.val := by
      have hbij : (Finset.univ.filter (fun k : Fin (n + 1) => k.val < j.val)).card =
          (Finset.range j.val).card := by
        apply Finset.card_bij (fun k _ => k.val)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr hk
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro m hm
          have hm' := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
      rw [hbij, Finset.card_range]
    rw [← hcard_eq]
    exact Finset.card_le_card hsub
  have hdiff_le : (Sb.card : ℝ) - (Sa.card : ℝ) ≤ -2 := by
    have h1 : (j.val + 2 : ℝ) ≤ (Sa.card : ℝ) := by exact_mod_cast hSa_ge
    have h2 : (Sb.card : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hSb_le
    linarith
  have hprod_le : ((Sb.card : ℝ) - (Sa.card : ℝ)) * Real.pi ≤ -2 * Real.pi := by
    nlinarith [Real.pi_pos]
  linarith [Real.pi_pos]

private lemma common_of_convex_factored {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → CR)
    (hconv : ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i) = 1 →
      ∃ a : Fin (n + 1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * f i z) a) :
    common n f := by
  have hsingle : ∀ i : ι, ∃ a : Fin (n + 1) → ℝ, factored (f i) a := by
    intro i
    obtain ⟨a, ha⟩ := hconv (Pi.single i 1)
      (fun k => by by_cases h : k = i <;> simp [h])
      (by simp)
    refine ⟨a, ?_⟩
    have heq : (fun z => ∑ k, (((Pi.single i (1 : ℝ) : ι → ℝ) k) : ℂ) * f k z) = f i := by
      funext z
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rwa [heq] at ha
  choose a ha using hsingle
  have hpair : ∀ i k : ι, ∀ j : Fin n, a i (Fin.castSucc j) ≤ a k (Fin.succ j) := by
    intro i k
    apply pair_interlacing_of_convex_factored (ha k) (ha i)
    intro t ht0 ht1
    let c : ι → ℝ := fun r => (if r = k then 1 - t else 0) + (if r = i then t else 0)
    have hc0 : ∀ r, 0 ≤ c r := by
      intro r; dsimp [c]; split_ifs <;> linarith
    have hc1 : ∑ r, c r = 1 := by
      dsimp [c]; rw [Finset.sum_add_distrib]; simp
    obtain ⟨d, hd⟩ := hconv c hc0 hc1
    refine ⟨d, ?_⟩
    have heq : (fun z => ∑ r, (c r : ℂ) * f r z) =
        (fun z => ((1 - t : ℝ) : ℂ) * f k z + (t : ℂ) * f i z) := by
      funext z
      have h1 : ∀ r, (c r : ℂ) * f r z =
          (if r = k then ((1 - t : ℝ) : ℂ) * f r z else 0) +
          (if r = i then (t : ℂ) * f r z else 0) := by
        intro r; dsimp [c]
        by_cases h1 : r = k <;> by_cases h2 : r = i
        · simp only [eq_true h1, eq_true h2, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_sub,
            Complex.ofReal_one]
          ring
        · simp only [eq_true h1, eq_false h2, ↓reduceIte, add_zero]
        · simp only [eq_false h1, eq_true h2, ↓reduceIte, zero_add]
        · simp only [eq_false h1, eq_false h2, ↓reduceIte, add_zero, Complex.ofReal_zero, zero_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      simp
    rwa [heq] at hd
  let b : Fin n → ℝ := fun j =>
    (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun i => a i (Fin.castSucc j))
  refine ⟨b, ?_, ?_⟩
  · intro j₁ j₂ hj
    apply Finset.sup'_le
    intro i _
    exact ((ha i).1 (Fin.castSucc_le_castSucc_iff.mpr hj)).trans
      (Finset.le_sup' (fun r => a r (Fin.castSucc j₂)) (Finset.mem_univ i))
  · intro i
    refine ⟨a i, ha i, fun j => ⟨?_, ?_⟩⟩
    · exact Finset.le_sup' (fun r => a r (Fin.castSucc j)) (Finset.mem_univ i)
    · apply Finset.sup'_le
      intro r _
      exact hpair r i j

-- ============================================================
-- Part 2: Interlacing Family for Leaves via `iter16` and `prove_claim_18`
-- ============================================================

private lemma outerM_posSemidef {d : ℕ} (u : Vec d) : (outerM u).PosSemidef := by
  have h : outerM u = (Matrix.replicateCol (Fin 1) u) * (1 : Mat 1) * (Matrix.replicateCol (Fin 1) u)ᴴ := by
    ext i j
    simp [outerM, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.replicateCol_apply]
  rw [h]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same (Matrix.replicateCol (Fin 1) u)

private lemma posSemidef_finset_sum_smul {d : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (M : ι → Mat d) (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, (w i : ℂ) • M i).PosSemidef := by
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have haM : ((w a : ℂ) • M a).PosSemidef := by
      have h1 : (w a : ℂ) = ((w a : ℝ) : ℂ) := rfl
      have h2 : (M a).PosSemidef := hM a (Finset.mem_insert_self a s)
      have h3 : 0 ≤ (w a : ℂ) := by
        rw [Complex.nonneg_iff]
        exact ⟨hw a (Finset.mem_insert_self a s), rfl⟩
      exact h2.smul h3
    exact haM.add (ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi)))

private lemma factored_const_mul {d : ℕ} {f : CR} {a : Fin d → ℝ}
    (hf : factored f a) {c : ℝ} (hc : 0 < c) :
    factored (fun z => (c : ℂ) * f z) a := by
  rcases hf with ⟨hmono, k, hk, hfeq⟩
  refine ⟨hmono, c * k, mul_pos hc hk, fun z => ?_⟩
  dsimp only
  rw [hfeq, Complex.ofReal_mul, mul_assoc]

private lemma leaf_family {d m : ℕ} (l : Fin m → ℕ)
    (v : (i : Fin m) → Fin (l i) → Vec (d + 1))
    (p : (i : Fin m) → Fin (l i) → ℝ) (hp : weights p) :
    family d l (leaf v p) := by
  have hl_pos : ∀ i, 0 < l i := by
    intro i
    by_contra h0
    have hi0 : l i = 0 := by omega
    have hs := hp.2 i
    have hempty : IsEmpty (Fin (l i)) := hi0 ▸ Fin.isEmpty
    simp at hs
  constructor
  · intro s
    let l1 : Fin m → ℕ := fun _ => 1
    let v1 : (i : Fin m) → Fin (l1 i) → Vec (d + 1) := fun i _ => v i (s i)
    let p1 : (i : Fin m) → Fin (l1 i) → ℝ := fun _ _ => 1
    have hmixed : ∀ z : ℂ, charF (∑ i, outerM (v i (s i))) z =
        mixed (fun i => outerM (v i (s i))) z := by
      intro z
      have h16 := iter16 l1 v1 p1 (fun _ => by simp [p1, l1]) (z • (1 : Mat (d + 1)))
      have hlhs : (∑ t : ChoiceAt l1, (∏ i, (p1 i (t i) : ℂ)) *
          (z • (1 : Mat (d + 1)) - ∑ i, outerM (v1 i (t i))).det) =
          charF (∑ i, outerM (v i (s i))) z := by
        have : Unique (ChoiceAt l1) :=
          ⟨⟨fun _ => ⟨0, by simp [l1]⟩⟩, fun t => funext fun i =>
            Fin.ext (Nat.lt_one_iff.mp (t i).isLt)⟩
        rw [Fintype.sum_unique]
        simp [p1, v1, charF]
      have hrhs : (fun i : Fin m => fun F => act (∑ j : Fin (l1 i), (p1 i j : ℂ) • outerM (v1 i j)) F) =
          (fun i F => act (outerM (v i (s i))) F) := by
        funext i F
        have hi : (∑ j : Fin (l1 i), (p1 i j : ℂ) • outerM (v1 i j)) = outerM (v i (s i)) := by
          simp [l1, p1, v1]
        rw [hi]
      rw [hlhs, hrhs] at h16
      exact h16
    obtain ⟨a, ha⟩ := prove_claim_18 (d + 1) m (fun i => outerM (v i (s i)))
      (fun i => outerM_posSemidef (v i (s i)))
    have hprod_pos : 0 < ∏ i, p i (s i) := Finset.prod_pos (fun i _ => hp.1 i (s i))
    have hleaf_eq : leaf v p s = fun z => ((∏ i, p i (s i) : ℝ) : ℂ) * mixed (fun i => outerM (v i (s i))) z := by
      funext z
      unfold leaf
      rw [Complex.ofReal_prod, hmixed z]
    rw [hleaf_eq]
    exact ⟨a, factored_const_mul ha hprod_pos⟩
  · intro s i
    have : Nonempty (Fin (l i)) := ⟨⟨0, hl_pos i⟩⟩
    apply common_of_convex_factored
    intro α hα0 hα1
    let Ppref : ℝ := ∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i), p k (s k)
    have hPpref_pos : 0 < Ppref := Finset.prod_pos (fun k _ => hp.1 k (s k))
    let Sα : ℝ := ∑ j : Fin (l i), α j * p i j
    have hSα_pos : 0 < Sα := by
      have hne : ∃ j0 : Fin (l i), 0 < α j0 := by
        by_contra hall
        push Not at hall
        have hzero : ∑ j : Fin (l i), α j = 0 :=
          Finset.sum_eq_zero (fun j _ => le_antisymm (hall j) (hα0 j))
        linarith
      rcases hne with ⟨j0, hj0⟩
      exact lt_of_lt_of_le (mul_pos hj0 (hp.1 i j0))
        (Finset.single_le_sum (fun j _ => mul_nonneg (hα0 j) (hp.1 i j).le) (Finset.mem_univ j0))
    let l' : Fin m → ℕ := fun k => if k < i then 1 else l k
    let v' : (k : Fin m) → Fin (l' k) → Vec (d + 1) := fun k =>
      if h : k < i then fun _ => v k (s k)
      else fun j => v k ⟨j.val, by simpa [l', h] using j.isLt⟩
    let p' : (k : Fin m) → Fin (l' k) → ℝ := fun k =>
      if h : k < i then fun _ => 1
      else if h2 : k = i then fun j => α ⟨j.val, by simpa [l', h, h2] using j.isLt⟩ *
        p i ⟨j.val, by simpa [l', h, h2] using j.isLt⟩ / Sα
      else fun j => p k ⟨j.val, by simpa [l', h] using j.isLt⟩
    have hp'_sum : ∀ k, ∑ j : Fin (l' k), p' k j = 1 := by
      intro k
      by_cases h : k < i
      · have hlk : l' k = 1 := by simp [l', h]
        have h1 : ∀ j : Fin (l' k), p' k j = 1 := by intro j; simp [p', h]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlk, nsmul_eq_mul,
          Nat.cast_one, mul_one]
      · by_cases h2 : k = i
        · subst h2
          have heq : (∑ j : Fin (l' k), p' k j) = (∑ j : Fin (l k), α j * p k j / Sα) := by
            apply Finset.sum_bij (fun j _ => ⟨j.val, by have := j.isLt; simp only [l', h, ↓reduceIte] at this; exact this⟩)
            · intro _ _; exact Finset.mem_univ _
            · intro j1 _ j2 _ he; exact Fin.ext (congrArg (Fin.val : Fin (l k) → ℕ) he)
            · intro j _; exact ⟨⟨j.val, by simp only [l', h, ↓reduceIte]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro j _; simp [p']
          rw [heq, ← Finset.sum_div]
          exact div_self hSα_pos.ne'
        · have heq : (∑ j : Fin (l' k), p' k j) = ∑ j : Fin (l k), p k j := by
            apply Finset.sum_bij (fun j _ => ⟨j.val, by have := j.isLt; simp only [l', h, ↓reduceIte] at this; exact this⟩)
            · intro _ _; exact Finset.mem_univ _
            · intro j1 _ j2 _ he; exact Fin.ext (congrArg (Fin.val : Fin (l k) → ℕ) he)
            · intro j _; exact ⟨⟨j.val, by simp only [l', h, ↓reduceIte]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro j _; simp [p', h, h2]
          rw [heq]; exact hp.2 k
    let Bα : Fin m → Mat (d + 1) := fun k => ∑ j : Fin (l' k), (p' k j : ℂ) • outerM (v' k j)
    have hBα_psd : ∀ k, (Bα k).PosSemidef := by
      intro k
      apply posSemidef_finset_sum_smul
      · intro j _
        dsimp [p']
        split_ifs
        · norm_num
        · exact div_nonneg (mul_nonneg (hα0 _) (hp.1 i _).le) hSα_pos.le
        · exact (hp.1 k _).le
      · intro j _; exact outerM_posSemidef _
    obtain ⟨a, ha⟩ := prove_claim_18 (d + 1) m Bα hBα_psd
    have hcomb_eq : (fun z : ℂ =>
        ∑ j : Fin (l i), (α j : ℂ) * ∑ t : ChoiceAt l,
          if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then leaf v p t z else 0) =
        (fun z : ℂ => ((Ppref * Sα : ℝ) : ℂ) * mixed Bα z) := by
      funext z
      have h16 := iter16 l' v' p' hp'_sum (z • (1 : Mat (d + 1)))
      have hmixed_eq : mixed Bα z =
          ∑ t' : ChoiceAt l', (∏ k, (p' k (t' k) : ℂ)) * charF (∑ k, outerM (v' k (t' k))) z :=
        h16.symm
      rw [hmixed_eq, Finset.mul_sum]
      -- Simplify LHS to a sum over {t : ChoiceAt l | ∀ k < i, t k = s k}
      have hlhs1 : (∑ j : Fin (l i), (α j : ℂ) * ∑ t : ChoiceAt l,
            if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then leaf v p t z else 0) =
          ∑ t ∈ (Finset.univ : Finset (ChoiceAt l)).filter (fun t => ∀ k : Fin m, k < i → t k = s k),
            (α (t i) : ℂ) * leaf v p t z := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ t : ChoiceAt l,
            (∑ j : Fin (l i), (α j : ℂ) *
              if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then leaf v p t z else 0) =
            if (∀ k : Fin m, k < i → t k = s k) then (α (t i) : ℂ) * leaf v p t z else 0 := by
          intro t
          by_cases ht : ∀ k : Fin m, k < i → t k = s k
          · simp only [eq_true ht, true_and, ↓reduceIte]
            rw [Finset.sum_eq_single (t i)]
            · simp
            · intro j _ hj
              have hne' : ¬ t i = j := Ne.symm hj
              simp only [hne', ↓reduceIte, mul_zero]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · simp only [eq_false ht, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        simp_rw [hstep]
        rw [← Finset.sum_filter]
      rw [hlhs1]
      apply Finset.sum_bij (fun (t : ChoiceAt l) _ (k : Fin m) =>
        if hk : k < i then ⟨0, by simp [l', hk]⟩
        else ⟨(t k).val, by simp [l', hk]⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro t1 ht1 t2 ht2 heq
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        funext k
        by_cases hk : k < i
        · rw [h1 k hk, h2 k hk]
        · have hk_eq := congrFun heq k
          simp only [hk, ↓reduceDIte] at hk_eq
          exact Fin.ext (congrArg (Fin.val : Fin (l' k) → ℕ) hk_eq)
      · intro t' _
        let t : ChoiceAt l := fun k =>
          if hk : k < i then s k
          else ⟨(t' k).val, by simpa [l', hk] using (t' k).isLt⟩
        refine ⟨t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro k hk; simp [t, hk]
        · funext k
          by_cases hk : k < i
          · simp only [hk, ↓reduceDIte]
            apply Fin.ext
            have hlt1 : (t' k).val < 1 := by simpa [l', hk] using (t' k).isLt
            change 0 = (t' k).val
            omega
          · simp only [t, hk, ↓reduceDIte]
      · intro t ht
        have hpref := (Finset.mem_filter.mp ht).2
        have hmat : (∑ k : Fin m, outerM (v' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
            else ⟨(t k).val, by simp [l', hk]⟩))) =
            ∑ k : Fin m, outerM (v k (t k)) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k < i
          · simp [v', hk, hpref k hk]
          · simp [v', hk]
        rw [hmat]
        unfold leaf
        have hwt : (α (t i) : ℂ) * (∏ k : Fin m, (p k (t k) : ℂ)) =
            ((Ppref * Sα : ℝ) : ℂ) *
              ∏ k : Fin m, (p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                else ⟨(t k).val, by simp [l', hk]⟩) : ℂ) := by
          have hR : α (t i) * (∏ k : Fin m, p k (t k)) =
              (Ppref * Sα) *
                ∏ k : Fin m, p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                  else ⟨(t k).val, by simp [l', hk]⟩) := by
            have hsplit1 : (∏ k : Fin m, p k (t k)) =
                (∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i), p k (t k)) *
                (∏ k ∈ Finset.univ.filter (fun k : Fin m => ¬ k < i), p k (t k)) :=
              (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m => k < i)
                (fun k => p k (t k))).symm
            have hsplit2 : (∏ k : Fin m, p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                  else ⟨(t k).val, by simp [l', hk]⟩)) =
                (∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i),
                  p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                    else ⟨(t k).val, by simp [l', hk]⟩)) *
                (∏ k ∈ Finset.univ.filter (fun k : Fin m => ¬ k < i),
                  p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                    else ⟨(t k).val, by simp [l', hk]⟩)) :=
              (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m => k < i) _).symm
            have hlt1 : (∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i), p k (t k)) = Ppref := by
              apply Finset.prod_congr rfl
              intro k hk
              rw [hpref k (Finset.mem_filter.mp hk).2]
            have hlt2 : (∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i),
                p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                  else ⟨(t k).val, by simp [l', hk]⟩)) = 1 := by
              apply Finset.prod_eq_one
              intro k hk
              have hk' := (Finset.mem_filter.mp hk).2
              simp [p', hk']
            have hi_mem : i ∈ Finset.univ.filter (fun k : Fin m => ¬ k < i) := by simp
            have hge1 := Finset.mul_prod_erase (Finset.univ.filter (fun k : Fin m => ¬ k < i))
              (fun k => p k (t k)) hi_mem
            have hge2 := Finset.mul_prod_erase (Finset.univ.filter (fun k : Fin m => ¬ k < i))
              (fun k => p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                else ⟨(t k).val, by simp [l', hk]⟩)) hi_mem
            have herase_eq : (∏ k ∈ (Finset.univ.filter (fun k : Fin m => ¬ k < i)).erase i,
                p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                  else ⟨(t k).val, by simp [l', hk]⟩)) =
                ∏ k ∈ (Finset.univ.filter (fun k : Fin m => ¬ k < i)).erase i, p k (t k) := by
              apply Finset.prod_congr rfl
              intro k hk
              have hk_ne : k ≠ i := (Finset.mem_erase.mp hk).1
              have hk_nlt : ¬ k < i := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
              simp [p', hk_nlt, hk_ne]
            have hi_val : p' i (if hk : i < i then ⟨0, by exfalso; exact lt_irrefl i hk⟩
                else ⟨(t i).val, by simp only [l', lt_irrefl, ↓reduceIte]; exact (t i).isLt⟩) =
                α (t i) * p i (t i) / Sα := by
              simp [p']
            rw [hsplit1, hlt1, ← hge1, hsplit2, hlt2, one_mul, ← hge2, hi_val, herase_eq]
            field_simp [hSα_pos.ne']
          have hC : ((α (t i) * (∏ k : Fin m, p k (t k)) : ℝ) : ℂ) =
              (((Ppref * Sα) * ∏ k : Fin m, p' k (if hk : k < i then ⟨0, by simp [l', hk]⟩
                else ⟨(t k).val, by simp [l', hk]⟩) : ℝ) : ℂ) := by
            exact_mod_cast hR
          simpa [Complex.ofReal_mul, Complex.ofReal_prod] using hC
        rw [← mul_assoc, hwt, mul_assoc]
    rw [hcomb_eq]
    exact ⟨a, factored_const_mul ha (mul_pos hPpref_pos hSα_pos)⟩

-- ============================================================
-- Part 3: Barrier Monotonicity, Convexity & Step Lemmas via 1D Pole Decomposition
-- ============================================================

private lemma realStable_pderiv_sub {m : ℕ} {p : Multi m} (hp : realStable p) (j : Fin m) :
    realStable (p - MvPolynomial.pderiv j p) := by
  intro z hz
  let q := linearSlice14 j z p
  have hval (a : Multi m) : (linearSlice14 j z a).eval (z j) =
      MvPolynomial.eval₂ Complex.ofRealHom z a := by
    rw [sliceEval14, Function.update_eq_self]
  have nz : q.eval (z j) ≠ 0 := by unfold q; rw [hval]; exact hp _ hz
  have hr : ∀ r ∈ q.roots, r.im < (z j).im := by
    intro r hr
    have qr : q.eval r = 0 := (Polynomial.mem_roots (by intro e; simp [e] at nz)).mp hr
    rw [show q = linearSlice14 j z p from rfl, sliceEval14] at qr
    by_contra! bad
    apply hp _ _ qr
    intro k
    by_cases hk : k = j
    · subst k; simpa using (hz j).trans_le bad
    · simpa [hk] using hz k
  have e := (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero nz
  intro bad
  have eq : q.eval (z j) = q.derivative.eval (z j) := by
    unfold q
    rw [sliceDeriv14, hval, hval]
    change MvPolynomial.eval₂Hom Complex.ofRealHom z (p - MvPolynomial.pderiv j p) = 0 at bad
    rw [map_sub] at bad
    exact sub_eq_zero.mp bad
  have hdiv : q.derivative.eval (z j) / q.eval (z j) = 1 := by
    rw [← eq, div_self nz]
  rw [hdiv] at e
  rcases sumNegative14 (z j) q.roots hr with h0 | hneg
  · rw [h0] at e; exact one_ne_zero e
  · rw [← e] at hneg; simp at hneg

private lemma isAbove_add_nonneg {m : ℕ} {p : Multi m} {z t : RV m}
    (hz : isAbove p z) (ht : ∀ i, 0 ≤ t i) : isAbove p (z + t) := by
  intro u hu
  rw [add_assoc]
  exact hz (t + u) (fun i => add_nonneg (ht i) (hu i))

private lemma barrier_nonneg_of_isAbove {m : ℕ} {p : Multi m} {z : RV m}
    (hp : realStable p) (hz : isAbove p z) (i : Fin m) : 0 ≤ barrier p i z := by
  obtain ⟨r, l, c, hc, hq, hne, hbar, hsum⟩ := prove_claim_35 m p z i hp hz
  rw [hbar, hsum]
  apply Finset.sum_nonneg
  intro k _
  have hlt : l k < z i := by
    by_contra hge
    push Not at hge
    have hpos : 0 < valR p (Function.update z i (l k)) := by
      have hupd : Function.update z i (l k) = z + Pi.single i (l k - z i) := by
        funext a
        by_cases ha : a = i
        · subst ha; simp
        · simp [ha]
      rw [hupd]
      exact hz (Pi.single i (l k - z i)) (fun a => by
        by_cases ha : a = i
        · subst ha; simp; linarith
        · simp [ha])
    have hzero : valR p (Function.update z i (l k)) = 0 := by
      dsimp only at hq
      rw [hq, Finset.prod_eq_zero (Finset.mem_univ k) (by simp), mul_zero]
    linarith
  exact div_nonneg zero_le_one (sub_pos.mpr hlt).le

private lemma poly_eval_div_pow_tendsto (P : Polynomial ℝ) (u : ℂ) (k : ℕ) (hk : P.natDegree ≤ k) :
    Filter.Tendsto (fun r : ℝ => P.eval₂ Complex.ofRealHom ((r : ℂ) * u) / ((r : ℂ) ^ k))
      Filter.atTop (nhds ((P.coeff k : ℂ) * u ^ k)) := by
  have heq : ∀ᶠ r : ℝ in Filter.atTop,
      P.eval₂ Complex.ofRealHom ((r : ℂ) * u) / ((r : ℂ) ^ k) =
        ∑ j ∈ Finset.range (k + 1), (P.coeff j : ℂ) * u ^ j * ((r : ℂ) ^ (k - j))⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Polynomial.eval₂_eq_sum_range' (f := Complex.ofRealHom) (x := (r : ℂ) * u) (n := k + 1)
      (Nat.lt_succ_of_le hk), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_pow, show (r : ℂ) ^ k = (r : ℂ) ^ j * (r : ℂ) ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk]]
    change ((P.coeff j : ℂ) * ((r : ℂ) ^ j * u ^ j)) / ((r : ℂ) ^ j * (r : ℂ) ^ (k - j)) =
      (P.coeff j : ℂ) * u ^ j * ((r : ℂ) ^ (k - j))⁻¹
    field_simp [hrC]
  rw [Filter.tendsto_congr' heq]
  have htarget : ((P.coeff k : ℂ) * u ^ k) =
      ∑ j ∈ Finset.range (k + 1), if j = k then (P.coeff k : ℂ) * u ^ k else 0 := by
    rw [Finset.sum_ite_eq']
    simp
  rw [htarget]
  apply finset_tendsto_sum
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hje : j = k
  · subst hje
    simp only [Nat.sub_self, pow_zero, inv_one, mul_one, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [hje, ↓reduceIte]
    have hpos : 0 < k - j := by omega
    have hinv : Filter.Tendsto (fun r : ℝ => ((r : ℂ) ^ (k - j))⁻¹) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ r : ℝ, 0 < r → ‖((r : ℂ) ^ (k - j))⁻¹‖ = (r ^ (k - j))⁻¹ := by
        intro r hr
        rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hnorm_ev : ∀ᶠ r : ℝ in Filter.atTop, ‖((r : ℂ) ^ (k - j))⁻¹‖ = (r ^ (k - j))⁻¹ := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        exact hnorm r hr
      rw [Filter.tendsto_congr' hnorm_ev]
      exact tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop hpos.ne')
    simpa using tendsto_const_nhds.mul hinv

private lemma multiset_linear_prod_natDegree {c : ℝ} (hc : c ≠ 0) (L : Multiset ℝ) :
    (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).natDegree = L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have hprod_ne : (Polynomial.C c * (s.map (fun μ => Polynomial.X - Polynomial.C μ)).prod) ≠ 0 := by
      apply mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
      apply multiset_prod_ne_zero
      intro p hp
      obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hp
      exact Polynomial.X_sub_C_ne_zero μ
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ← mul_assoc,
      mul_comm (Polynomial.C c), mul_assoc,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hprod_ne,
      Polynomial.natDegree_X_sub_C, ih, add_comm]

private lemma multiset_linear_prod_ne_zero {c : ℝ} (hc : c ≠ 0) (L : Multiset ℝ) :
    Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod ≠ 0 := by
  apply mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
  apply multiset_prod_ne_zero
  intro p hp
  obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hp
  exact Polynomial.X_sub_C_ne_zero μ

private lemma multiset_linear_prod_eval {c : ℝ} (L : Multiset ℝ) (x : ℝ) :
    (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval x =
      c * (L.map (fun μ => x - μ)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      ← mul_assoc, mul_comm (Polynomial.C c), mul_assoc, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih]
    ring

private lemma multiset_linear_prod_eval₂_C {c : ℝ} (L : Multiset ℝ) (w : ℂ) :
    (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval₂ Complex.ofRealHom w =
      (c : ℂ) * (L.map (fun μ : ℝ => w - (μ : ℂ))).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      ← mul_assoc, mul_comm (Polynomial.C c), mul_assoc, Polynomial.eval₂_mul,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, ih]
    change (w - (a : ℂ)) * ((c : ℂ) * (Multiset.map (fun μ : ℝ => w - (μ : ℂ)) s).prod) =
      (c : ℂ) * ((w - (a : ℂ)) * (Multiset.map (fun μ : ℝ => w - (μ : ℂ)) s).prod)
    ring

private lemma exists_coprime_reduce_multiset :
    ∀ (k : ℕ) (c : ℝ) (L : Multiset ℝ) (R : Polynomial ℝ),
      L.card = k → c ≠ 0 → (∀ μ ∈ L, μ < 0) →
      (R = 0 ∨ R.natDegree < L.card) →
      ∃ (L₁ : Multiset ℝ) (R₁ : Polynomial ℝ),
        (∀ μ ∈ L₁, μ < 0) ∧
        (R₁ = 0 ∨ R₁.natDegree < L₁.card) ∧
        (∀ μ ∈ L₁, R₁.eval μ ≠ 0) ∧
        (∀ w : ℂ, (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval₂ Complex.ofRealHom w ≠ 0 →
          (Polynomial.C c * (L₁.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval₂ Complex.ofRealHom w ≠ 0 ∧
          R.eval₂ Complex.ofRealHom w /
            (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval₂ Complex.ofRealHom w =
          R₁.eval₂ Complex.ofRealHom w /
            (Polynomial.C c * (L₁.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval₂ Complex.ofRealHom w) := by
  intro k
  induction k with
  | zero =>
    intro c L R hcard hc hneg hdeg
    have hL0 : L = 0 := Multiset.card_eq_zero.mp hcard
    subst hL0
    have hR0 : R = 0 := by
      rcases hdeg with rfl | hlt
      · rfl
      · simp at hlt
    subst hR0
    exact ⟨0, 0, by simp, Or.inl rfl, by simp, fun w hw => ⟨hw, rfl⟩⟩
  | succ k ih =>
    intro c L R hcard hc hneg hdeg
    by_cases hcom : ∃ μ ∈ L, R.eval μ = 0
    · obtain ⟨μ, hμL, hRμ⟩ := hcom
      let L' := L.erase μ
      have hL_eq : L = μ ::ₘ L' := (Multiset.cons_erase hμL).symm
      have hL'_card : L'.card = k := by
        have := congrArg Multiset.card hL_eq
        rw [Multiset.card_cons, hcard] at this
        omega
      obtain ⟨R', hR'⟩ := Polynomial.dvd_iff_isRoot.mpr hRμ
      have hR'_deg : R' = 0 ∨ R'.natDegree < L'.card := by
        by_cases h0 : R' = 0
        · exact Or.inl h0
        · right
          have hRne : R ≠ 0 := by
            rw [hR']; exact mul_ne_zero (Polynomial.X_sub_C_ne_zero μ) h0
          rcases hdeg with rfl | hlt
          · exact (hRne rfl).elim
          · have hnd : R.natDegree = 1 + R'.natDegree := by
              rw [hR', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) h0,
                Polynomial.natDegree_X_sub_C]
            omega
      obtain ⟨L₁, R₁, hneg₁, hdeg₁, hcop₁, hquot₁⟩ :=
        ih c L' R' hL'_card hc (fun a ha => hneg a (Multiset.mem_of_mem_erase ha)) hR'_deg
      refine ⟨L₁, R₁, hneg₁, hdeg₁, hcop₁, fun w hw => ?_⟩
      have hA_fac : (Polynomial.C c * (L.map (fun a => Polynomial.X - Polynomial.C a)).prod).eval₂ Complex.ofRealHom w =
          (w - (μ : ℂ)) *
            (Polynomial.C c * (L'.map (fun a => Polynomial.X - Polynomial.C a)).prod).eval₂ Complex.ofRealHom w := by
        rw [hL_eq, multiset_linear_prod_eval₂_C, multiset_linear_prod_eval₂_C,
          Multiset.map_cons, Multiset.prod_cons]
        ring
      have hR_fac : R.eval₂ Complex.ofRealHom w = (w - (μ : ℂ)) * R'.eval₂ Complex.ofRealHom w := by
        rw [hR', Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        simp
      rw [hA_fac] at hw
      have hwμ : w - (μ : ℂ) ≠ 0 := left_ne_zero_of_mul hw
      have hwA' : (Polynomial.C c * (L'.map (fun a => Polynomial.X - Polynomial.C a)).prod).eval₂ Complex.ofRealHom w ≠ 0 :=
        right_ne_zero_of_mul hw
      obtain ⟨hA₁_ne, hq_eq⟩ := hquot₁ w hwA'
      refine ⟨hA₁_ne, ?_⟩
      rw [hA_fac, hR_fac, mul_div_mul_left _ _ hwμ, hq_eq]
    · push Not at hcom
      exact ⟨L, R, hneg, hdeg, hcom, fun w hw => ⟨hw, rfl⟩⟩

private lemma real_rational_pfrac {c : ℝ} (hc : c ≠ 0) (L : Multiset ℝ)
    (hneg : ∀ μ ∈ L, μ < 0) (B : Polynomial ℝ)
    (hIm : ∀ w : ℂ, 0 < w.im →
      (B.eval₂ Complex.ofRealHom w /
        (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval₂ Complex.ofRealHom w).im ≤ 0)
    (hnonneg : ∀ s : ℝ, 0 ≤ s →
      0 ≤ B.eval s / (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval s) :
    ∃ (β : ℝ) (S : Finset ℝ) (res : ℝ → ℝ),
      (∀ μ ∈ S, μ < 0 ∧ 0 < res μ) ∧
      ∀ s : ℝ, (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval s ≠ 0 →
        B.eval s / (Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod).eval s =
          β + ∑ μ ∈ S, res μ / (s - μ) := by
  let A : Polynomial ℝ := Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod
  have hA_ne : A ≠ 0 := multiset_linear_prod_ne_zero hc L
  have hA_deg : A.natDegree = L.card := multiset_linear_prod_natDegree hc L
  have hA_im_ne : ∀ w : ℂ, 0 < w.im → A.eval₂ Complex.ofRealHom w ≠ 0 := by
    intro w hw
    dsimp [A]
    rw [multiset_linear_prod_eval₂_C]
    apply mul_ne_zero (by exact_mod_cast hc)
    apply multiset_prod_ne_zero
    intro z hz
    obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hz
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  let Q : Polynomial ℝ := B / A
  let R : Polynomial ℝ := B % A
  have hdiv_mod : A * Q + R = B := EuclideanDomain.div_add_mod B A
  have hR_deg : R = 0 ∨ R.natDegree < A.natDegree := by
    by_cases hR0 : R = 0
    · exact Or.inl hR0
    · right
      have hlt := Polynomial.degree_mod_lt B hA_ne
      rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hA_ne] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hBA_split : ∀ w : ℂ, A.eval₂ Complex.ofRealHom w ≠ 0 →
      B.eval₂ Complex.ofRealHom w / A.eval₂ Complex.ofRealHom w =
        Q.eval₂ Complex.ofRealHom w + R.eval₂ Complex.ofRealHom w / A.eval₂ Complex.ofRealHom w := by
    intro w hw
    have h1 : B.eval₂ Complex.ofRealHom w =
        A.eval₂ Complex.ofRealHom w * Q.eval₂ Complex.ofRealHom w + R.eval₂ Complex.ofRealHom w := by
      rw [← hdiv_mod, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [h1, add_div, mul_div_cancel_left₀ _ hw]
  -- Step 1: Show Q.natDegree = 0 (Q is constant)
  have hRA_tendsto_zero : ∀ u : ℂ, u ≠ 0 →
      Filter.Tendsto (fun r : ℝ =>
        R.eval₂ Complex.ofRealHom ((r : ℂ) * u) / A.eval₂ Complex.ofRealHom ((r : ℂ) * u))
        Filter.atTop (nhds 0) := by
    intro u hu
    rcases hR_deg with hR0 | hRlt
    · simp only [hR0, Polynomial.eval₂_zero, zero_div]; exact tendsto_const_nhds
    · have hnum : Filter.Tendsto (fun r : ℝ =>
          R.eval₂ Complex.ofRealHom ((r : ℂ) * u) / ((r : ℂ) ^ A.natDegree))
          Filter.atTop (nhds 0) := by
        simpa [Polynomial.coeff_eq_zero_of_natDegree_lt hRlt] using
          poly_eval_div_pow_tendsto R u A.natDegree hRlt.le
      have hden : Filter.Tendsto (fun r : ℝ =>
          A.eval₂ Complex.ofRealHom ((r : ℂ) * u) / ((r : ℂ) ^ A.natDegree))
          Filter.atTop (nhds ((A.leadingCoeff : ℂ) * u ^ A.natDegree)) := by
        rw [Polynomial.leadingCoeff]
        exact poly_eval_div_pow_tendsto A u A.natDegree le_rfl
      have hden_ne : (A.leadingCoeff : ℂ) * u ^ A.natDegree ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hA_ne) (pow_ne_zero _ hu)
      have heq : ∀ᶠ r : ℝ in Filter.atTop,
          R.eval₂ Complex.ofRealHom ((r : ℂ) * u) / A.eval₂ Complex.ofRealHom ((r : ℂ) * u) =
            (R.eval₂ Complex.ofRealHom ((r : ℂ) * u) / ((r : ℂ) ^ A.natDegree)) /
            (A.eval₂ Complex.ofRealHom ((r : ℂ) * u) / ((r : ℂ) ^ A.natDegree)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        have hrC : (r : ℂ) ^ A.natDegree ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
        rw [div_div_div_cancel_right₀ hrC]
      rw [Filter.tendsto_congr' heq]
      have h0div := hnum.div hden hden_ne
      rwa [zero_div] at h0div
  have hQ_deg0 : Q.natDegree = 0 := by
    by_contra hQd
    have hQne : Q ≠ 0 := by intro h0; rw [h0] at hQd; simp at hQd
    have hQpos : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hQd
    have hQ_sign : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
        Q.leadingCoeff * Real.sin ((Q.natDegree : ℝ) * θ) ≤ 0 := by
      intro θ hθ0 hθpi
      let u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
      have hu_im : 0 < u.im := by
        dsimp [u]
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
        exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hQtend : Filter.Tendsto (fun r : ℝ =>
          (B.eval₂ Complex.ofRealHom ((r : ℂ) * u) / A.eval₂ Complex.ofRealHom ((r : ℂ) * u)) /
            ((r : ℂ) ^ Q.natDegree))
          Filter.atTop (nhds ((Q.leadingCoeff : ℂ) * u ^ Q.natDegree)) := by
        have heq : ∀ᶠ r : ℝ in Filter.atTop,
            (B.eval₂ Complex.ofRealHom ((r : ℂ) * u) / A.eval₂ Complex.ofRealHom ((r : ℂ) * u)) /
              ((r : ℂ) ^ Q.natDegree) =
            Q.eval₂ Complex.ofRealHom ((r : ℂ) * u) / ((r : ℂ) ^ Q.natDegree) +
            (R.eval₂ Complex.ofRealHom ((r : ℂ) * u) / A.eval₂ Complex.ofRealHom ((r : ℂ) * u)) *
              ((r : ℂ) ^ Q.natDegree)⁻¹ := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
          have hw_im : 0 < ((r : ℂ) * u).im := by
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            exact mul_pos hr hu_im
          rw [hBA_split _ (hA_im_ne _ hw_im), add_div, div_eq_mul_inv (R.eval₂ _ _ / _)]
        rw [Filter.tendsto_congr' heq]
        have h1 : Filter.Tendsto (fun r : ℝ =>
            Q.eval₂ Complex.ofRealHom ((r : ℂ) * u) / ((r : ℂ) ^ Q.natDegree))
            Filter.atTop (nhds ((Q.leadingCoeff : ℂ) * u ^ Q.natDegree)) := by
          rw [Polynomial.leadingCoeff]
          exact poly_eval_div_pow_tendsto Q u Q.natDegree le_rfl
        have h2 : Filter.Tendsto (fun r : ℝ => ((r : ℂ) ^ Q.natDegree)⁻¹) Filter.atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm_ev : ∀ᶠ r : ℝ in Filter.atTop, ‖((r : ℂ) ^ Q.natDegree)⁻¹‖ = (r ^ Q.natDegree)⁻¹ := by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
            rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
          rw [Filter.tendsto_congr' hnorm_ev]
          exact tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop hQd)
        have h12 := h1.add ((hRA_tendsto_zero u hu_ne).mul h2)
        simpa using h12
      have hIm_tend : Filter.Tendsto (fun r : ℝ =>
          ((B.eval₂ Complex.ofRealHom ((r : ℂ) * u) / A.eval₂ Complex.ofRealHom ((r : ℂ) * u)) /
            ((r : ℂ) ^ Q.natDegree)).im)
          Filter.atTop (nhds (((Q.leadingCoeff : ℂ) * u ^ Q.natDegree).im)) :=
        (Complex.continuous_im.tendsto _).comp hQtend
      have hle : ((Q.leadingCoeff : ℂ) * u ^ Q.natDegree).im ≤ 0 := by
        apply le_of_tendsto hIm_tend
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        have hw_im : 0 < ((r : ℂ) * u).im := by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos hr hu_im
        have hreal : ((r : ℂ) ^ Q.natDegree) = ((r ^ Q.natDegree : ℝ) : ℂ) := by norm_cast
        rw [hreal, Complex.div_ofReal_im]
        exact div_nonpos_of_nonpos_of_nonneg (hIm _ hw_im) (pow_nonneg hr.le _)
      have him_eq : ((Q.leadingCoeff : ℂ) * u ^ Q.natDegree).im =
          Q.leadingCoeff * Real.sin ((Q.natDegree : ℝ) * θ) := by
        dsimp [u]
        rw [← Complex.exp_nat_mul, show (Q.natDegree : ℂ) * (Complex.I * (θ : ℂ)) =
          (((Q.natDegree : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.ofReal_im, zero_add,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, add_zero, mul_one]
      rwa [him_eq] at hle
    by_cases hQ2 : 2 ≤ Q.natDegree
    · have h1 := hQ_sign (Real.pi / (2 * (Q.natDegree : ℝ)))
        (div_pos Real.pi_pos (by positivity))
        (by
          rw [div_lt_iff₀ (by positivity)]
          have hQ2R : (2 : ℝ) ≤ (Q.natDegree : ℝ) := by exact_mod_cast hQ2
          nlinarith [Real.pi_pos])
      have hsin1 : Real.sin ((Q.natDegree : ℝ) * (Real.pi / (2 * (Q.natDegree : ℝ)))) = 1 := by
        have hqne : (Q.natDegree : ℝ) ≠ 0 := by positivity
        rw [show (Q.natDegree : ℝ) * (Real.pi / (2 * (Q.natDegree : ℝ))) = Real.pi / 2 by field_simp]
        exact Real.sin_pi_div_two
      rw [hsin1, mul_one] at h1
      have h2 := hQ_sign (3 * Real.pi / (2 * (Q.natDegree : ℝ)))
        (div_pos (by linarith [Real.pi_pos]) (by positivity))
        (by
          rw [div_lt_iff₀ (by positivity)]
          have hQ2R : (2 : ℝ) ≤ (Q.natDegree : ℝ) := by exact_mod_cast hQ2
          nlinarith [Real.pi_pos])
      have hsin2 : Real.sin ((Q.natDegree : ℝ) * (3 * Real.pi / (2 * (Q.natDegree : ℝ)))) = -1 := by
        have hqne : (Q.natDegree : ℝ) ≠ 0 := by positivity
        rw [show (Q.natDegree : ℝ) * (3 * Real.pi / (2 * (Q.natDegree : ℝ))) =
          Real.pi / 2 + Real.pi by field_simp; ring]
        rw [Real.sin_add_pi, Real.sin_pi_div_two]
      rw [hsin2, mul_neg_one] at h2
      have hlc0 : Q.leadingCoeff = 0 := by linarith
      exact Polynomial.leadingCoeff_ne_zero.mpr hQne hlc0
    · have hQ1 : Q.natDegree = 1 := by omega
      have h1 := hQ_sign (Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rw [hQ1, Nat.cast_one, one_mul, Real.sin_pi_div_two, mul_one] at h1
      have hlc_neg : Q.leadingCoeff < 0 :=
        lt_of_le_of_ne h1 (Polynomial.leadingCoeff_ne_zero.mpr hQne)
      -- For large real s > 0, B.eval s / A.eval s = Q.leadingCoeff * s + Q.coeff 0 + R.eval s / A.eval s < 0
      have hreal_tend : Filter.Tendsto (fun s : ℝ => (B.eval s / A.eval s) / s)
          Filter.atTop (nhds Q.leadingCoeff) := by
        have hC_tend : Filter.Tendsto (fun s : ℝ =>
            (B.eval₂ Complex.ofRealHom (s : ℂ) / A.eval₂ Complex.ofRealHom (s : ℂ)) / (s : ℂ))
            Filter.atTop (nhds (Q.leadingCoeff : ℂ)) := by
          have heq : ∀ᶠ s : ℝ in Filter.atTop,
              (B.eval₂ Complex.ofRealHom (s : ℂ) / A.eval₂ Complex.ofRealHom (s : ℂ)) / (s : ℂ) =
              Q.eval₂ Complex.ofRealHom ((s : ℂ) * 1) / ((s : ℂ) ^ 1) +
              (R.eval₂ Complex.ofRealHom ((s : ℂ) * 1) / A.eval₂ Complex.ofRealHom ((s : ℂ) * 1)) *
                ((s : ℂ) ^ 1)⁻¹ := by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
            have hAs : A.eval s ≠ 0 := by
              dsimp [A]
              rw [multiset_linear_prod_eval]
              apply mul_ne_zero hc
              apply multiset_prod_ne_zero
              intro y hy
              obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hy
              linarith [hneg μ hμ]
            have hAsC : A.eval₂ Complex.ofRealHom (s : ℂ) ≠ 0 := by
              rw [poly_eval₂_ofReal]
              exact_mod_cast hAs
            rw [hBA_split _ hAsC, add_div, div_eq_mul_inv (R.eval₂ _ _ / _), mul_one, pow_one]
          rw [Filter.tendsto_congr' heq]
          have h1' : Filter.Tendsto (fun s : ℝ =>
              Q.eval₂ Complex.ofRealHom ((s : ℂ) * 1) / ((s : ℂ) ^ 1))
              Filter.atTop (nhds (Q.leadingCoeff : ℂ)) := by
            have := poly_eval_div_pow_tendsto Q 1 1 (by omega)
            rw [Polynomial.leadingCoeff, hQ1]
            simpa using this
          have h2' : Filter.Tendsto (fun s : ℝ => ((s : ℂ) ^ 1)⁻¹) Filter.atTop (nhds 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have hnorm_ev : ∀ᶠ s : ℝ in Filter.atTop, ‖((s : ℂ) ^ 1)⁻¹‖ = s⁻¹ := by
              filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
              rw [pow_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
            rw [Filter.tendsto_congr' hnorm_ev]
            exact tendsto_inv_atTop_zero
          simpa using h1'.add ((hRA_tendsto_zero 1 one_ne_zero).mul h2')
        have hre := (Complex.continuous_re.tendsto _).comp hC_tend
        have heqR : ∀ s : ℝ,
            ((B.eval₂ Complex.ofRealHom (s : ℂ) / A.eval₂ Complex.ofRealHom (s : ℂ)) / (s : ℂ)).re =
            (B.eval s / A.eval s) / s := by
          intro s
          rw [poly_eval₂_ofReal, poly_eval₂_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re]
        simpa [Function.comp_def, heqR] using hre
      have hge0 : 0 ≤ Q.leadingCoeff := by
        apply ge_of_tendsto hreal_tend
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
        exact div_nonneg (hnonneg s hs.le) hs.le
      linarith
  let β : ℝ := Q.coeff 0
  have hQ_eq : Q = Polynomial.C β := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
  -- Step 2: Reduce R/A to coprime R₁/A₁ with L₁
  have hR_deg' : R = 0 ∨ R.natDegree < L.card := by rwa [← hA_deg]
  obtain ⟨L₁, R₁, hneg₁, hdeg₁, hcop₁, hquot₁⟩ :=
    exists_coprime_reduce_multiset L.card c L R rfl hc hneg hR_deg'
  let A₁ : Polynomial ℝ := Polynomial.C c * (L₁.map (fun μ => Polynomial.X - Polynomial.C μ)).prod
  have hIm₁ : ∀ w : ℂ, 0 < w.im →
      (R₁.eval₂ Complex.ofRealHom w / A₁.eval₂ Complex.ofRealHom w).im ≤ 0 := by
    intro w hw
    have hwA := hA_im_ne w hw
    have hq := (hquot₁ w hwA).2
    rw [← hq]
    have hsplit := hBA_split w hwA
    rw [hQ_eq, Polynomial.eval₂_C] at hsplit
    have h1 : (B.eval₂ Complex.ofRealHom w / A.eval₂ Complex.ofRealHom w).im =
        (R.eval₂ Complex.ofRealHom w / A.eval₂ Complex.ofRealHom w).im := by
      rw [hsplit, Complex.add_im]
      simp
    rw [← h1]
    exact hIm w hw
  -- Step 3: Show every μ ∈ L₁ has multiplicity 1 and positive residue
  have hmult1_and_pos : ∀ μ ∈ L₁,
      L₁.count μ = 1 ∧
      0 < R₁.eval μ /
        (Polynomial.C c * ((L₁.erase μ).map (fun a => Polynomial.X - Polynomial.C a)).prod).eval μ := by
    intro μ hμL₁
    let k : ℕ := L₁.count μ
    have hk_pos : 1 ≤ k := Multiset.count_pos.mpr hμL₁
    let L₂ : Multiset ℝ := L₁.filter (fun a => a ≠ μ)
    have hL₁_split : L₁ = Multiset.replicate k μ + L₂ := by
      ext a
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases ha : a = μ
      · subst ha; simp [k]
      · simp [ha, Ne.symm ha]
    let A₂ : Polynomial ℝ := Polynomial.C c * (L₂.map (fun a => Polynomial.X - Polynomial.C a)).prod
    have hA₂_ne : A₂.eval μ ≠ 0 := by
      dsimp [A₂]
      rw [multiset_linear_prod_eval]
      apply mul_ne_zero hc
      apply multiset_prod_ne_zero
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
      have hane : a ≠ μ := (Multiset.mem_filter.mp ha).2
      exact sub_ne_zero.mpr (Ne.symm hane)
    have hR₁_ne : R₁.eval μ ≠ 0 := hcop₁ μ hμL₁
    have hA₁_fac : ∀ w : ℂ, A₁.eval₂ Complex.ofRealHom w =
        (w - (μ : ℂ)) ^ k * A₂.eval₂ Complex.ofRealHom w := by
      intro w
      dsimp [A₁, A₂]
      rw [hL₁_split, multiset_linear_prod_eval₂_C, multiset_linear_prod_eval₂_C,
        Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
      ring
    have hres_sign : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
        -(R₁.eval μ / A₂.eval μ) * Real.sin ((k : ℝ) * θ) ≤ 0 := by
      intro θ hθ0 hθpi
      let u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hu_im : 0 < u.im := by
        dsimp [u]
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
        exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      let w : ℝ → ℂ := fun ε => (μ : ℂ) + (ε : ℂ) * u
      have hw_tend : Filter.Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ : ℂ)) := by
        have h1 : Filter.Tendsto (fun ε : ℝ => (ε : ℂ) * u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have : Filter.Tendsto (fun ε : ℝ => (ε : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using this.mul tendsto_const_nhds
        simpa [w] using tendsto_const_nhds.add h1
      have hR_tend : Filter.Tendsto (fun ε => R₁.eval₂ Complex.ofRealHom (w ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Polynomial.eval μ R₁ : ℝ) : ℂ)) := by
        have hcont : Continuous (fun z : ℂ => R₁.eval₂ Complex.ofRealHom z) := by
          rw [show (fun z : ℂ => R₁.eval₂ Complex.ofRealHom z) = (R₁.map Complex.ofRealHom).eval by
            funext z; rw [Polynomial.eval_map]]
          exact (R₁.map Complex.ofRealHom).continuous
        rw [← poly_eval₂_ofReal R₁ μ]
        exact (hcont.tendsto _).comp hw_tend
      have hA₂_tend : Filter.Tendsto (fun ε => A₂.eval₂ Complex.ofRealHom (w ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Polynomial.eval μ A₂ : ℝ) : ℂ)) := by
        have hcont : Continuous (fun z : ℂ => A₂.eval₂ Complex.ofRealHom z) := by
          rw [show (fun z : ℂ => A₂.eval₂ Complex.ofRealHom z) = (A₂.map Complex.ofRealHom).eval by
            funext z; rw [Polynomial.eval_map]]
          exact (A₂.map Complex.ofRealHom).continuous
        rw [← poly_eval₂_ofReal A₂ μ]
        exact (hcont.tendsto _).comp hw_tend
      have hprod_tend : Filter.Tendsto (fun ε : ℝ =>
          ((ε : ℂ) ^ k) * (R₁.eval₂ Complex.ofRealHom (w ε) / A₁.eval₂ Complex.ofRealHom (w ε)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((((Polynomial.eval μ R₁ : ℝ) : ℂ) / ((Polynomial.eval μ A₂ : ℝ) : ℂ)) * (u ^ k)⁻¹)) := by
        have heq : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
            ((ε : ℂ) ^ k) * (R₁.eval₂ Complex.ofRealHom (w ε) / A₁.eval₂ Complex.ofRealHom (w ε)) =
            (R₁.eval₂ Complex.ofRealHom (w ε) / A₂.eval₂ Complex.ofRealHom (w ε)) * (u ^ k)⁻¹ := by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hε)
          have huC : u ≠ 0 := Complex.exp_ne_zero _
          rw [hA₁_fac (w ε)]
          have hsub : w ε - (μ : ℂ) = (ε : ℂ) * u := by dsimp [w]; ring
          rw [hsub, mul_pow]
          field_simp [hεC, huC]
        rw [Filter.tendsto_congr' heq]
        exact (hR_tend.div hA₂_tend (by exact_mod_cast hA₂_ne)).mul tendsto_const_nhds
      have hle : ((((Polynomial.eval μ R₁ : ℝ) : ℂ) / ((Polynomial.eval μ A₂ : ℝ) : ℂ)) * (u ^ k)⁻¹).im ≤ 0 := by
        apply le_of_tendsto ((Complex.continuous_im.tendsto _).comp hprod_tend)
        filter_upwards [self_mem_nhdsWithin] with ε hε
        dsimp only [Function.comp_def]
        have hw_im : 0 < (w ε).im := by
          dsimp [w]
          simp only [Complex.ofReal_im, zero_add, Complex.mul_im,
            Complex.ofReal_re, zero_mul, add_zero]
          exact mul_pos hε hu_im
        have hreal : ((ε : ℂ) ^ k) = ((ε ^ k : ℝ) : ℂ) := by norm_cast
        rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hε.le _) (hIm₁ (w ε) hw_im)
      have him_eq : ((((Polynomial.eval μ R₁ : ℝ) : ℂ) / ((Polynomial.eval μ A₂ : ℝ) : ℂ)) * (u ^ k)⁻¹).im =
          -(R₁.eval μ / A₂.eval μ) * Real.sin ((k : ℝ) * θ) := by
        dsimp [u]
        rw [← Complex.ofReal_div, ← Complex.exp_nat_mul, ← Complex.exp_neg,
          show -((k : ℂ) * (Complex.I * (θ : ℂ))) = (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.add_im,
          Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, Real.sin_neg]
        ring
      rwa [him_eq] at hle
    have hk1 : k = 1 := by
      by_contra hk_ne1
      have hk2 : 2 ≤ k := by omega
      have h1 := hres_sign (Real.pi / (2 * (k : ℝ)))
        (div_pos Real.pi_pos (by positivity))
        (by
          rw [div_lt_iff₀ (by positivity)]
          have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith [Real.pi_pos])
      have hsin1 : Real.sin ((k : ℝ) * (Real.pi / (2 * (k : ℝ)))) = 1 := by
        have hkne : (k : ℝ) ≠ 0 := by positivity
        rw [show (k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi / 2 by field_simp]
        exact Real.sin_pi_div_two
      rw [hsin1, mul_one] at h1
      have h2 := hres_sign (3 * Real.pi / (2 * (k : ℝ)))
        (div_pos (by linarith [Real.pi_pos]) (by positivity))
        (by
          rw [div_lt_iff₀ (by positivity)]
          have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith [Real.pi_pos])
      have hsin2 : Real.sin ((k : ℝ) * (3 * Real.pi / (2 * (k : ℝ)))) = -1 := by
        have hkne : (k : ℝ) ≠ 0 := by positivity
        rw [show (k : ℝ) * (3 * Real.pi / (2 * (k : ℝ))) = Real.pi / 2 + Real.pi by field_simp; ring]
        rw [Real.sin_add_pi, Real.sin_pi_div_two]
      rw [hsin2, mul_neg_one, neg_neg] at h2
      have h0 : R₁.eval μ / A₂.eval μ = 0 := by linarith
      exact div_ne_zero hR₁_ne hA₂_ne h0
    have hL₂_eq : L₂ = L₁.erase μ := by
      ext a
      rw [Multiset.count_filter]
      by_cases ha : a = μ
      · subst ha
        rw [Multiset.count_erase_self]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        change 0 = k - 1; omega
      · rw [Multiset.count_erase_of_ne ha]
        simp [ha]
    have hpos_res : 0 < R₁.eval μ / A₂.eval μ := by
      have h1 := hres_sign (Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rw [hk1, Nat.cast_one, one_mul, Real.sin_pi_div_two, mul_one] at h1
      exact lt_of_le_of_ne (by linarith) (Ne.symm (div_ne_zero hR₁_ne hA₂_ne))
    refine ⟨hk1, ?_⟩
    simpa [A₂, hL₂_eq] using hpos_res
  -- Step 4: Lagrange interpolation for R₁ / A₁
  have hL₁_nodup : L₁.Nodup :=
    Multiset.nodup_iff_count_le_one.mpr (fun μ => by
      by_cases hμ : μ ∈ L₁
      · exact (hmult1_and_pos μ hμ).1.le
      · simp [Multiset.count_eq_zero.mpr hμ])
  let S : Finset ℝ := ⟨L₁, hL₁_nodup⟩
  let A_cof : ℝ → Polynomial ℝ := fun μ =>
    Polynomial.C c * ∏ a ∈ S.erase μ, (Polynomial.X - Polynomial.C a)
  let res : ℝ → ℝ := fun μ => R₁.eval μ / (A_cof μ).eval μ
  have hS_val : S.val = L₁ := rfl
  have hA₁_finset : A₁ = Polynomial.C c * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := rfl
  have hAcof_eq : ∀ μ ∈ S,
      A_cof μ = Polynomial.C c * ((L₁.erase μ).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    intro μ _; rfl
  have hres_pos : ∀ μ ∈ S, μ < 0 ∧ 0 < res μ := by
    intro μ hμ
    have hμL₁ : μ ∈ L₁ := hμ
    refine ⟨hneg₁ μ hμL₁, ?_⟩
    dsimp [res]
    rw [hAcof_eq μ hμ]
    exact (hmult1_and_pos μ hμL₁).2
  have hR₁_interp : R₁ = ∑ μ ∈ S, Polynomial.C (res μ) * A_cof μ := by
    let P : Polynomial ℝ := R₁ - ∑ μ ∈ S, Polynomial.C (res μ) * A_cof μ
    have hP_zero : P = 0 := by
      by_contra hPne
      have hP_roots : ∀ μ ∈ S, P.eval μ = 0 := by
        intro μ hμ
        dsimp [P]
        rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
        rw [Finset.sum_eq_single μ]
        · rw [Polynomial.eval_mul, Polynomial.eval_C]
          have hAcof_ne : (A_cof μ).eval μ ≠ 0 := by
            have hpos := (hres_pos μ hμ).2
            intro h0
            dsimp [res] at hpos
            rw [h0, div_zero] at hpos
            linarith
          dsimp [res]
          rw [div_mul_cancel₀ _ hAcof_ne, sub_self]
        · intro a ha haμ
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          have hμ_mem : μ ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm haμ, hμ⟩
          have h0 : (A_cof a).eval μ = 0 := by
            dsimp [A_cof]
            rw [Polynomial.eval_mul, Polynomial.eval_prod,
              Finset.prod_eq_zero hμ_mem (by simp), mul_zero]
          rw [h0, mul_zero]
        · intro hnot; exact (hnot hμ).elim
      have hP_deg_lt : P.natDegree < S.card := by
        have hS_pos : 0 < S.card := by
          by_contra h0
          have hSc0 : S.card = 0 := by omega
          have hL0 : L₁.card = 0 := hSc0
          have hR₁0 : R₁ = 0 := by
            rcases hdeg₁ with rfl | hlt
            · rfl
            · omega
          have hSe : S = ∅ := Finset.card_eq_zero.mp hSc0
          apply hPne
          simp [P, hR₁0, hSe]
        have hsum_deg : (∑ μ ∈ S, Polynomial.C (res μ) * A_cof μ).natDegree < S.card := by
          have hle : (∑ μ ∈ S, Polynomial.C (res μ) * A_cof μ).natDegree ≤ S.card - 1 := by
            apply Polynomial.natDegree_sum_le_of_forall_le
            intro μ hμ
            have h1 : (Polynomial.C (res μ) * A_cof μ).natDegree ≤ (A_cof μ).natDegree :=
              Polynomial.natDegree_C_mul_le _ _
            have h2 : (A_cof μ).natDegree = (L₁.erase μ).card := by
              rw [hAcof_eq μ hμ]
              exact multiset_linear_prod_natDegree hc (L₁.erase μ)
            have h3 : (L₁.erase μ).card = S.card - 1 := by
              have hμL₁ : μ ∈ L₁ := hμ
              have := congrArg Multiset.card (Multiset.cons_erase hμL₁)
              rw [Multiset.card_cons] at this
              change (L₁.erase μ).card = L₁.card - 1
              omega
            omega
          omega
        have hR₁_lt : R₁.natDegree < S.card := by
          rcases hdeg₁ with rfl | hlt
          · simpa using hS_pos
          · exact hlt
        exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hR₁_lt hsum_deg)
      have hsub : S ⊆ P.roots.toFinset := by
        intro μ hμ
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        exact hP_roots μ hμ
      have hcard_le : S.card ≤ P.natDegree :=
        (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
      omega
    exact sub_eq_zero.mp hP_zero
  refine ⟨β, S, res, hres_pos, fun s hsA => ?_⟩
  have hsAC : A.eval₂ Complex.ofRealHom (s : ℂ) ≠ 0 := by
    rw [poly_eval₂_ofReal]
    exact_mod_cast hsA
  obtain ⟨hsA₁C, hq_eqC⟩ := hquot₁ (s : ℂ) hsAC
  have hsplitC := hBA_split (s : ℂ) hsAC
  rw [hQ_eq, Polynomial.eval₂_C, hq_eqC] at hsplitC
  have hBA_R : B.eval s / A.eval s = β + R₁.eval s / A₁.eval s := by
    apply Complex.ofReal_injective
    have hsplitC' : ((Polynomial.eval s B : ℝ) : ℂ) / ((Polynomial.eval s A : ℝ) : ℂ) =
        (β : ℂ) + ((Polynomial.eval s R₁ : ℝ) : ℂ) / ((Polynomial.eval s A₁ : ℝ) : ℂ) := by
      simpa [A₁, poly_eval₂_ofReal] using hsplitC
    simpa using hsplitC'
  have hsA₁ : A₁.eval s ≠ 0 := by
    intro h0; apply hsA₁C
    rw [poly_eval₂_ofReal, h0, Complex.ofReal_zero]
  rw [hBA_R]
  congr 1
  rw [hR₁_interp, Polynomial.eval_finsetSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro μ hμ
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hA₁_split : A₁.eval s = (s - μ) * (A_cof μ).eval s := by
    rw [hA₁_finset, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [← Finset.mul_prod_erase S (fun j => Polynomial.eval s (Polynomial.X - Polynomial.C j)) hμ]
    dsimp [A_cof]
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hAcof_ne : (A_cof μ).eval s ≠ 0 := by
    rw [hA₁_split] at hsA₁
    exact right_ne_zero_of_mul hsA₁
  rw [hA₁_split]
  field_simp [hAcof_ne]

private noncomputable def realSlice {m : ℕ} (j : Fin m) (z : RV m) : Multi m →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun r => if r = j then Polynomial.C (z j) + Polynomial.X else Polynomial.C (z r))

private lemma realSlice_eval {m : ℕ} (j : Fin m) (z : RV m) (P : Multi m) (s : ℝ) :
    (realSlice j z P).eval s = valR P (z + Pi.single j s) := by
  unfold valR realSlice
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p r hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]

private lemma realSlice_eval₂_C {m : ℕ} (j : Fin m) (z : RV m) (P : Multi m) (w : ℂ) :
    (realSlice j z P).eval₂ Complex.ofRealHom w =
      MvPolynomial.eval₂ Complex.ofRealHom (fun r => (z r : ℂ) + (Pi.single j w : Vec m) r) P := by
  unfold realSlice
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p r hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.eval₂_mul]
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]

private lemma barrier_monotone_convex_and_deriv {m : ℕ} {p : Multi m} {z : RV m}
    (hp : realStable p) (hz : isAbove p z) (i j : Fin m) {δ : ℝ} (hδ : 0 ≤ δ) :
    barrier p i (z + Pi.single j δ) ≤ barrier p i z ∧
    deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ ≤ 0 ∧
    barrier p i (z + Pi.single j δ) ≤ barrier p i z +
      δ * deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ := by
  -- Both i = j and i ≠ j give a pole-sum representation β + ∑ c_k / (s - μ_k) on {s | A(s) ≠ 0}
  have hrep : ∃ (β : ℝ) (S : Finset ℝ) (res : ℝ → ℝ) (U : Set ℝ),
      IsOpen U ∧ (∀ s : ℝ, 0 ≤ s → s ∈ U) ∧
      (∀ μ ∈ S, μ < 0 ∧ 0 ≤ res μ) ∧
      ∀ s ∈ U, barrier p i (z + Pi.single j s) = β + ∑ μ ∈ S, res μ / (s - μ) := by
    by_cases hij : i = j
    · subst hij
      obtain ⟨r, l, c, hc, hq, _, _, _⟩ := prove_claim_35 m p z i hp hz
      have hl_lt : ∀ k : Fin r, l k < z i := by
        intro k
        by_contra hge
        push Not at hge
        have hpos : 0 < valR p (z + Pi.single i (l k - z i)) :=
          hz _ (fun a => by
            by_cases ha : a = i
            · subst ha; simp; linarith
            · simp [ha])
        have hupd : z + Pi.single i (l k - z i) = Function.update z i (l k) := by
          funext a
          by_cases ha : a = i
          · subst ha; simp
          · simp [ha]
        dsimp only at hq
        rw [hupd, hq, Finset.prod_eq_zero (Finset.mem_univ k) (by simp), mul_zero] at hpos
        linarith
      -- Aggregate residues by Finset image since Fin r may have duplicate roots l k
      let S : Finset ℝ := Finset.univ.image (fun k : Fin r => l k - z i)
      let res : ℝ → ℝ := fun μ => ((Finset.univ.filter (fun k : Fin r => l k - z i = μ)).card : ℝ)
      let U : Set ℝ := {s : ℝ | ∀ k : Fin r, l k - z i < s}
      have hU_open : IsOpen U := by
        have hU_eq : U = ⋂ k : Fin r, Set.Ioi (l k - z i) := by ext s; simp [U]
        rw [hU_eq]
        exact isOpen_iInter_of_finite (fun k => isOpen_Ioi)
      refine ⟨0, S, res, U, hU_open, fun s hs k => by linarith [hl_lt k], ?_, ?_⟩
      · intro μ hμ
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hμ
        exact ⟨by linarith [hl_lt k], Nat.cast_nonneg _⟩
      · intro s hs
        rw [zero_add]
        have hq_upd : ∀ t : ℝ, valR p (Function.update z i t) = c * ∏ k : Fin r, (t - l k) := hq
        have hbar_s : barrier p i (z + Pi.single i s) = ∑ k : Fin r, 1 / (s - (l k - z i)) := by
          have hz_s : ∀ t : ℝ, valR p (z + Pi.single i t) = c * ∏ k : Fin r, (t - (l k - z i)) := by
            intro t
            have hupd : z + Pi.single i t = Function.update z i (z i + t) := by
              funext a
              by_cases ha : a = i
              · subst ha; simp
              · simp [ha]
            rw [hupd, hq_upd]
            congr 1; apply Finset.prod_congr rfl; intro k _; ring
          have hderiv_val : deriv (fun t : ℝ => valR p (z + Pi.single i t)) s =
              valR (MvPolynomial.pderiv i p) (z + Pi.single i s) := by
            let zs : RV m := z + Pi.single i s
            have h1 := ((linearSlice14 i (fun a => (zs a : ℂ)) p).hasDerivAt (zs i : ℂ)).real_of_complex
            have heq : (fun t : ℝ => ((linearSlice14 i (fun a => (zs a : ℂ)) p).eval (t : ℂ)).re) =
                (fun t : ℝ => valR p (z + Pi.single i (t - z i))) := by
              funext t
              rw [sliceReal35, Complex.ofReal_re]
              congr 1; funext a
              by_cases ha : a = i
              · subst ha; simp [zs]
              · simp [zs, ha]
            rw [heq, sliceDeriv14, sliceReal35, Function.update_eq_self, Complex.ofReal_re] at h1
            have hzsi : zs i = z i + s := by simp [zs]
            rw [hzsi] at h1
            have hcomp := h1.comp s ((hasDerivAt_id s).const_add (z i))
            have hfun : (fun t : ℝ => valR p (z + Pi.single i (z i + t - z i))) =
                (fun t : ℝ => valR p (z + Pi.single i t)) := by
              funext t; simp
            simp only [Function.comp_def, mul_one] at hcomp
            rw [hfun] at hcomp
            exact hcomp.deriv
          have hprod_deriv : HasDerivAt (fun t : ℝ => c * ∏ k : Fin r, (t - (l k - z i)))
              (c * ∑ k : Fin r, ∏ a ∈ Finset.univ.erase k, (s - (l a - z i))) s := by
            have hd := hasDerivAt_finset_prod Finset.univ
              (fun k t => t - (l k - z i)) (fun _ => (1 : ℝ)) s
              (fun k _ => (hasDerivAt_id s).sub_const _)
            simpa using hd.const_mul c
          have hderiv2 : deriv (fun t : ℝ => valR p (z + Pi.single i t)) s =
              c * ∑ k : Fin r, ∏ a ∈ Finset.univ.erase k, (s - (l a - z i)) := by
            rw [show (fun t : ℝ => valR p (z + Pi.single i t)) =
              (fun t : ℝ => c * ∏ k : Fin r, (t - (l k - z i))) from funext hz_s]
            exact hprod_deriv.deriv
          unfold barrier
          rw [← hderiv_val, hderiv2, hz_s s, mul_div_mul_left _ _ hc, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro k _
          have hfac := Finset.mul_prod_erase Finset.univ (fun a : Fin r => s - (l a - z i)) (Finset.mem_univ k)
          have hne_prod : (∏ a ∈ Finset.univ.erase k, (s - (l a - z i))) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro a _; linarith [hs a]
          rw [← hfac]
          field_simp [hne_prod]
        rw [hbar_s]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin r))) (t := S)
          (g := fun k => l k - z i) (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k))
          (f := fun k => 1 / (s - (l k - z i)))
        rw [← hfib]
        apply Finset.sum_congr rfl
        intro μ _
        have hconst : (∑ k ∈ Finset.univ.filter (fun k : Fin r => l k - z i = μ), 1 / (s - (l k - z i))) =
            ∑ _k ∈ Finset.univ.filter (fun k : Fin r => l k - z i = μ), 1 / (s - μ) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [(Finset.mem_filter.mp hk).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        dsimp [res]; ring
    · -- Case i ≠ j: use realSlice + real_rational_pfrac!
      obtain ⟨r, l, c, hc, hq, _, _, _⟩ := prove_claim_35 m p z j hp hz
      have hl_lt : ∀ k : Fin r, l k < z j := by
        intro k
        by_contra hge
        push Not at hge
        have hpos : 0 < valR p (z + Pi.single j (l k - z j)) :=
          hz _ (fun a => by
            by_cases ha : a = j
            · subst ha; simp; linarith
            · simp [ha])
        have hupd : z + Pi.single j (l k - z j) = Function.update z j (l k) := by
          funext a
          by_cases ha : a = j
          · subst ha; simp
          · simp [ha]
        dsimp only at hq
        rw [hupd, hq, Finset.prod_eq_zero (Finset.mem_univ k) (by simp), mul_zero] at hpos
        linarith
      let L : Multiset ℝ := Multiset.ofList (List.ofFn (fun k : Fin r => l k - z j))
      have hL_neg : ∀ μ ∈ L, μ < 0 := by
        intro μ hμ
        rw [Multiset.mem_coe, List.mem_ofFn] at hμ
        obtain ⟨k, rfl⟩ := hμ
        linarith [hl_lt k]
      let A : Polynomial ℝ := Polynomial.C c * (L.map (fun μ => Polynomial.X - Polynomial.C μ)).prod
      have hA_eq : realSlice j z p = A := by
        apply Polynomial.funext
        intro s
        rw [realSlice_eval]
        have hupd : z + Pi.single j s = Function.update z j (z j + s) := by
          funext a
          by_cases ha : a = j
          · subst ha; simp
          · simp [ha]
        dsimp only at hq
        rw [hupd, hq]
        dsimp [A]
        rw [multiset_linear_prod_eval]
        congr 1
        dsimp [L]
        rw [List.map_ofFn, Fin.prod_ofFn]
        apply Finset.prod_congr rfl
        intro k _; dsimp only [Function.comp_def]; ring
      let B : Polynomial ℝ := realSlice j z (MvPolynomial.pderiv i p)
      have hIm : ∀ w : ℂ, 0 < w.im →
          (B.eval₂ Complex.ofRealHom w / A.eval₂ Complex.ofRealHom w).im ≤ 0 := by
        intro w hw
        have hA_ne : A.eval₂ Complex.ofRealHom w ≠ 0 := by
          dsimp [A]; rw [multiset_linear_prod_eval₂_C]
          apply mul_ne_zero (by exact_mod_cast hc)
          apply multiset_prod_ne_zero
          intro y hy
          obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hy
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        let u : ℝ → Vec m := fun ε a => (z a : ℂ) + (ε : ℂ) * Complex.I + (Pi.single j w : Vec m) a
        have hu_cont : ∀ a, Continuous (fun ε : ℝ => u ε a) := by
          intro a; dsimp [u]; fun_prop
        have hP_tend : Filter.Tendsto (fun ε : ℝ => MvPolynomial.eval₂ Complex.ofRealHom (u ε) p)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.eval₂ Complex.ofRealHom w)) := by
          have h0 : MvPolynomial.eval₂ Complex.ofRealHom (u 0) p = A.eval₂ Complex.ofRealHom w := by
            rw [← hA_eq, realSlice_eval₂_C]
            congr 1; funext a; simp [u]
          rw [← h0]
          exact ((continuousEval35 p u hu_cont).tendsto 0).mono_left nhdsWithin_le_nhds
        have hPi_tend : Filter.Tendsto
            (fun ε : ℝ => MvPolynomial.eval₂ Complex.ofRealHom (u ε) (MvPolynomial.pderiv i p))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (B.eval₂ Complex.ofRealHom w)) := by
          have h0 : MvPolynomial.eval₂ Complex.ofRealHom (u 0) (MvPolynomial.pderiv i p) =
              B.eval₂ Complex.ofRealHom w := by
            dsimp [B]; rw [realSlice_eval₂_C]
            congr 1; funext a; simp [u]
          rw [← h0]
          exact ((continuousEval35 (MvPolynomial.pderiv i p) u hu_cont).tendsto 0).mono_left
            nhdsWithin_le_nhds
        have hquot_tend : Filter.Tendsto (fun ε : ℝ =>
            (MvPolynomial.eval₂ Complex.ofRealHom (u ε) (MvPolynomial.pderiv i p) /
              MvPolynomial.eval₂ Complex.ofRealHom (u ε) p).im)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (B.eval₂ Complex.ofRealHom w / A.eval₂ Complex.ofRealHom w).im) :=
          (Complex.continuous_im.tendsto _).comp (hPi_tend.div hP_tend hA_ne)
        apply le_of_tendsto hquot_tend
        have hev_ne : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
            MvPolynomial.eval₂ Complex.ofRealHom (u ε) p ≠ 0 :=
          hP_tend.eventually (isOpen_ne.mem_nhds hA_ne)
        filter_upwards [self_mem_nhdsWithin, hev_ne] with ε hε hne
        let qC := linearSlice14 i (u ε) p
        have hq_val : qC.eval (u ε i) = MvPolynomial.eval₂ Complex.ofRealHom (u ε) p := by
          dsimp [qC]; rw [sliceEval14, Function.update_eq_self]
        have hqd_val : qC.derivative.eval (u ε i) =
            MvPolynomial.eval₂ Complex.ofRealHom (u ε) (MvPolynomial.pderiv i p) := by
          dsimp [qC]; rw [sliceDeriv14, sliceEval14, Function.update_eq_self]
        have hq_nz : qC.eval (u ε i) ≠ 0 := hq_val.symm ▸ hne
        have hr_im : ∀ r0 ∈ qC.roots, r0.im < (u ε i).im := by
          intro r0 hr0
          have hqr0 : qC.eval r0 = 0 := (Polynomial.mem_roots (by intro e; simp [e] at hq_nz)).mp hr0
          dsimp [qC] at hqr0
          rw [sliceEval14] at hqr0
          have hui : (u ε i).im = ε := by simp [u, hij]
          rw [hui]
          by_contra! hge
          apply hp (Function.update (u ε) i r0) _ hqr0
          intro a
          have hε0 : 0 < ε := Set.mem_Ioi.mp hε
          by_cases ha : a = i
          · subst ha; simpa using lt_of_lt_of_le hε0 hge
          · by_cases haj : a = j
            · subst haj; simp [u, ha]; linarith
            · simp [u, ha, haj]; exact hε0
        have hsum_eq := (IsAlgClosed.splits qC).eval_derivative_div_eval_of_ne_zero hq_nz
        rw [← hqd_val, ← hq_val, hsum_eq]
        rcases sumNegative14 (u ε i) qC.roots hr_im with h0 | hlt
        · rw [h0]; simp
        · exact hlt.le
      have hnonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ B.eval s / A.eval s := by
        intro s hs
        rw [← hA_eq]
        dsimp [B]
        rw [realSlice_eval, realSlice_eval]
        exact barrier_nonneg_of_isAbove hp
          (isAbove_add_nonneg hz (fun a => by
            by_cases ha : a = j
            · subst ha; simp [hs]
            · simp [ha])) i
      obtain ⟨β, S, res, hres_pos, hpf⟩ := real_rational_pfrac hc L hL_neg B hIm hnonneg
      let U : Set ℝ := {s : ℝ | A.eval s ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.preimage A.continuous
      have hU_nonneg : ∀ s : ℝ, 0 ≤ s → s ∈ U := by
        intro s hs
        show A.eval s ≠ 0
        rw [← hA_eq, realSlice_eval]
        have hpos : 0 < valR p (z + Pi.single j s) :=
          hz _ (fun a => by
            by_cases ha : a = j
            · subst ha; simp [hs]
            · simp [ha])
        exact hpos.ne'
      refine ⟨β, S, res, U, hU_open, hU_nonneg, fun μ hμ => ⟨(hres_pos μ hμ).1, (hres_pos μ hμ).2.le⟩, ?_⟩
      intro s hs
      unfold barrier
      rw [← realSlice_eval j z p s, ← realSlice_eval j z (MvPolynomial.pderiv i p) s, hA_eq]
      exact hpf s hs
  obtain ⟨β, S, res, U, hU_open, hU_nonneg, hres, hbar_eq⟩ := hrep
  have hderiv_at : HasDerivAt (fun s : ℝ => barrier p i (z + Pi.single j s))
      (∑ μ ∈ S, -(res μ) / (δ - μ) ^ 2) δ := by
    have hsum_deriv : HasDerivAt (fun s : ℝ => β + ∑ μ ∈ S, res μ / (s - μ))
        (∑ μ ∈ S, -(res μ) / (δ - μ) ^ 2) δ := by
      have hterms : HasDerivAt (fun s : ℝ => ∑ μ ∈ S, res μ / (s - μ))
          (∑ μ ∈ S, -(res μ) / (δ - μ) ^ 2) δ := by
        apply HasDerivAt.fun_sum
        intro μ hμ
        have hne : δ - μ ≠ 0 := by linarith [(hres μ hμ).1]
        have h1 : HasDerivAt (fun s : ℝ => s - μ) 1 δ := (hasDerivAt_id δ).sub_const μ
        have h2 := (hasDerivAt_const δ (res μ)).div h1 hne
        simpa [Pi.div_def] using h2
      simpa using hterms.const_add β
    apply hsum_deriv.congr_of_eventuallyEq
    filter_upwards [hU_open.mem_nhds (hU_nonneg δ hδ)] with s hs
    exact hbar_eq s hs
  have hbar0 : barrier p i z = β + ∑ μ ∈ S, res μ / (0 - μ) := by
    have h0 := hbar_eq 0 (hU_nonneg 0 le_rfl)
    simpa using h0
  have hbarδ : barrier p i (z + Pi.single j δ) = β + ∑ μ ∈ S, res μ / (δ - μ) :=
    hbar_eq δ (hU_nonneg δ hδ)
  rw [hderiv_at.deriv, hbarδ, hbar0]
  refine ⟨?_, ?_, ?_⟩
  · apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro μ hμ
    have hμ0 := (hres μ hμ).1
    have hres0 := (hres μ hμ).2
    exact div_le_div_of_nonneg_left hres0 (by linarith) (by linarith)
  · apply Finset.sum_nonpos
    intro μ hμ
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hres μ hμ).2) (sq_nonneg _)
  · rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro μ hμ
    have hμ0 := (hres μ hμ).1
    have hres0 := (hres μ hμ).2
    have ha : 0 < -μ := by linarith
    have hb : 0 < δ - μ := by linarith
    have hdiff : res μ / (0 - μ) + δ * (-(res μ) / (δ - μ) ^ 2) - res μ / (δ - μ) =
        res μ * δ ^ 2 / ((-μ) * (δ - μ) ^ 2) := by
      field_simp [ha.ne', hb.ne', hμ0.ne]
      ring
    have hnonneg : 0 ≤ res μ * δ ^ 2 / ((-μ) * (δ - μ) ^ 2) := by positivity
    linarith

private lemma barrier_monotone_add {m : ℕ} {p : Multi m} {z : RV m}
    (hp : realStable p) (hz : isAbove p z) (i : Fin m) :
    ∀ (t : RV m), (∀ k, 0 ≤ t k) → barrier p i (z + t) ≤ barrier p i z := by
  -- Induct on number of coordinates where t k ≠ 0
  suffices h : ∀ (S : Finset (Fin m)) (t : RV m),
      (∀ k, 0 ≤ t k) → (∀ k, k ∉ S → t k = 0) → barrier p i (z + t) ≤ barrier p i z by
    intro t ht
    exact h Finset.univ t ht (fun k hk => (hk (Finset.mem_univ k)).elim)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro t _ ht0
    have : t = 0 := funext (fun k => ht0 k (Finset.notMem_empty k))
    rw [this, add_zero]
  | @insert j S hj ih =>
    intro t ht hsupp
    let t' : RV m := Function.update t j 0
    have ht'0 : ∀ k, 0 ≤ t' k := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [t']
      · simp [t', hk, ht k]
    have ht'supp : ∀ k, k ∉ S → t' k = 0 := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; simp [t']
      · simp [t', hkj]
        exact hsupp k (by simp [hkj, hk])
    have hsplit : z + t = (z + t') + Pi.single j (t j) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [t']
      · simp [t', hkj]
    rw [hsplit]
    have h1 := (barrier_monotone_convex_and_deriv hp (isAbove_add_nonneg hz ht'0) i j (ht j)).1
    exact h1.trans (ih t' ht'0 ht'supp)

private lemma prove_claim_25_local : claim_25 := by
  intro m p z i hp hz hbar t ht
  have hp_pos : 0 < valR p (z + t) := hz t ht
  have hbar_le : barrier p i (z + t) ≤ barrier p i z := barrier_monotone_add hp hz i t ht
  have h1 : valR (p - MvPolynomial.pderiv i p) (z + t) =
      valR p (z + t) * (1 - barrier p i (z + t)) := by
    unfold barrier valR at hp_pos ⊢
    rw [map_sub]
    field_simp [hp_pos.ne']
  rw [h1]
  exact mul_pos hp_pos (by linarith)

private lemma prove_claim_26_local : claim_26 := by
  intro m p z j δ hp hz hδ hbarj i
  have hbarj_lt : barrier p j z < 1 := by
    have : 0 < 1 / δ := div_pos one_pos hδ
    linarith
  have habove_sub : isAbove (p - MvPolynomial.pderiv j p) z :=
    prove_claim_25_local m p z j hp hz hbarj_lt
  let z' : RV m := z + Pi.single j δ
  have hδ_vec : ∀ k : Fin m, 0 ≤ (Pi.single j δ : RV m) k := fun k => by
    by_cases hk : k = j
    · subst hk; simp [hδ.le]
    · simp [hk]
  have hsub_pos : 0 < valR (p - MvPolynomial.pderiv j p) z' := habove_sub _ hδ_vec
  refine ⟨hsub_pos.ne', ?_⟩
  have hp_pos : 0 < valR p z' := hz _ hδ_vec
  -- Compute derivative of barrier p i (z + Pi.single j s) at s = δ via quotient rule
  have hderiv_p : HasDerivAt (fun s : ℝ => valR p (z + Pi.single j s))
      (valR (MvPolynomial.pderiv j p) z') δ := by
    have h1 := ((linearSlice14 j (fun a => (z' a : ℂ)) p).hasDerivAt (z' j : ℂ)).real_of_complex
    have heq : (fun t : ℝ => ((linearSlice14 j (fun a => (z' a : ℂ)) p).eval (t : ℂ)).re) =
        (fun t : ℝ => valR p (z + Pi.single j (t - z j))) := by
      funext t
      rw [sliceReal35, Complex.ofReal_re]
      congr 1; funext a
      by_cases ha : a = j
      · subst ha; simp [z']
      · simp [z', ha]
    rw [heq, sliceDeriv14, sliceReal35, Function.update_eq_self, Complex.ofReal_re] at h1
    have hz'j : z' j = z j + δ := by simp [z']
    rw [hz'j] at h1
    have hcomp := h1.comp δ ((hasDerivAt_id δ).const_add (z j))
    have hfun : (fun t : ℝ => valR p (z + Pi.single j (z j + t - z j))) =
        (fun t : ℝ => valR p (z + Pi.single j t)) := by funext t; simp
    simp only [Function.comp_def, mul_one] at hcomp
    rw [hfun] at hcomp
    exact hcomp
  have hderiv_pi : HasDerivAt (fun s : ℝ => valR (MvPolynomial.pderiv i p) (z + Pi.single j s))
      (valR (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) z') δ := by
    have h1 := ((linearSlice14 j (fun a => (z' a : ℂ)) (MvPolynomial.pderiv i p)).hasDerivAt
      (z' j : ℂ)).real_of_complex
    have heq : (fun t : ℝ =>
          ((linearSlice14 j (fun a => (z' a : ℂ)) (MvPolynomial.pderiv i p)).eval (t : ℂ)).re) =
        (fun t : ℝ => valR (MvPolynomial.pderiv i p) (z + Pi.single j (t - z j))) := by
      funext t
      rw [sliceReal35, Complex.ofReal_re]
      congr 1; funext a
      by_cases ha : a = j
      · subst ha; simp [z']
      · simp [z', ha]
    rw [heq, sliceDeriv14, sliceReal35, Function.update_eq_self, Complex.ofReal_re] at h1
    have hz'j : z' j = z j + δ := by simp [z']
    rw [hz'j] at h1
    have hcomp := h1.comp δ ((hasDerivAt_id δ).const_add (z j))
    have hfun : (fun t : ℝ => valR (MvPolynomial.pderiv i p) (z + Pi.single j (z j + t - z j))) =
        (fun t : ℝ => valR (MvPolynomial.pderiv i p) (z + Pi.single j t)) := by funext t; simp
    simp only [Function.comp_def, mul_one] at hcomp
    rw [hfun] at hcomp
    exact hcomp
  have hbar_deriv : deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ =
      (valR (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) z' * valR p z' -
        valR (MvPolynomial.pderiv i p) z' * valR (MvPolynomial.pderiv j p) z') / (valR p z') ^ 2 := by
    have hq := hderiv_pi.div hderiv_p hp_pos.ne'
    exact hq.deriv
  have hcomm : MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) :=
    MvPolynomial.pderiv_comm i j p
  have h1_sub_barj : 0 < 1 - barrier p j z' := by
    have hsub_eq : valR (p - MvPolynomial.pderiv j p) z' = valR p z' * (1 - barrier p j z') := by
      unfold barrier valR at hp_pos ⊢; rw [map_sub]; field_simp [hp_pos.ne']
    nlinarith
  have hbar_sub_id : barrier (p - MvPolynomial.pderiv j p) i z' =
      barrier p i z' - deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ / (1 - barrier p j z') := by
    rw [hbar_deriv]
    unfold barrier valR
    simp only [map_sub]
    rw [hcomm]
    have hden : MvPolynomial.eval z' p - MvPolynomial.eval z' (MvPolynomial.pderiv j p) ≠ 0 := by
      have : MvPolynomial.eval z' p - MvPolynomial.eval z' (MvPolynomial.pderiv j p) =
          valR (p - MvPolynomial.pderiv j p) z' := by unfold valR; rw [map_sub]
      rw [this]; exact hsub_pos.ne'
    have hp_ne : MvPolynomial.eval z' p ≠ 0 := hp_pos.ne'
    have h1_ne : 1 - MvPolynomial.eval z' (MvPolynomial.pderiv j p) / MvPolynomial.eval z' p ≠ 0 :=
      h1_sub_barj.ne'
    field_simp [hp_ne, hden, h1_ne]
    ring
  obtain ⟨_, hderiv_nonpos, hconv_i⟩ := barrier_monotone_convex_and_deriv hp hz i j hδ.le
  have hbarj_mono : barrier p j z' ≤ barrier p j z :=
    (barrier_monotone_convex_and_deriv hp hz j j hδ.le).1
  have hinv_le : 1 / (1 - barrier p j z') ≤ δ := by
    have hge : 1 / δ ≤ 1 - barrier p j z' := by linarith
    rw [div_le_iff₀ h1_sub_barj]
    have := mul_le_mul_of_nonneg_left hge hδ.le
    rw [mul_one_div_cancel hδ.ne'] at this
    linarith
  have hstep : -deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ / (1 - barrier p j z') ≤
      -deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ * δ := by
    rw [div_eq_mul_inv, show (1 - barrier p j z')⁻¹ = 1 / (1 - barrier p j z') by rw [one_div]]
    exact mul_le_mul_of_nonneg_left hinv_le (neg_nonneg.mpr hderiv_nonpos)
  rw [hbar_sub_id]
  have hrew : barrier p i z' - deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ / (1 - barrier p j z') =
      barrier p i z' + (-deriv (fun s : ℝ => barrier p i (z + Pi.single j s)) δ) / (1 - barrier p j z') := by
    ring
  rw [hrew]
  linarith

-- ============================================================
-- Part 4: Determinantal Polynomial, Barrier Induction, Spectral Bound & Solution
-- ============================================================

private noncomputable def detPolyC {d m : ℕ} (A : Fin m → Mat d) : MvPolynomial (Fin m) ℂ :=
  Matrix.det (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (A i).map MvPolynomial.C)

private noncomputable def detPoly {d m : ℕ} (A : Fin m → Mat d) : Multi m :=
  ∑ s ∈ (detPolyC A).support, MvPolynomial.monomial s ((detPolyC A).coeff s).re

private lemma detPolyC_eval {d m : ℕ} (A : Fin m → Mat d) (z : Vec m) :
    MvPolynomial.eval z (detPolyC A) = (∑ i : Fin m, z i • A i).det := by
  unfold detPolyC
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

private lemma detPoly_eval₂ {d m : ℕ} (A : Fin m → Mat d) (hA : ∀ i, (A i).PosSemidef) (z : Vec m) :
    MvPolynomial.eval₂ Complex.ofRealHom z (detPoly A) = (∑ i : Fin m, z i • A i).det := by
  let P_im : Multi m := ∑ s ∈ (detPolyC A).support, MvPolynomial.monomial s ((detPolyC A).coeff s).im
  have hP_im_eval : ∀ x : RV m, MvPolynomial.eval x P_im =
      (MvPolynomial.eval (fun i => (x i : ℂ)) (detPolyC A)).im := by
    intro x
    dsimp [P_im]
    rw [map_sum, MvPolynomial.eval_eq', Complex.im_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [MvPolynomial.eval_monomial]
    have hprod_univ : s.prod (fun i e => x i ^ e) = ∏ i : Fin m, x i ^ s i :=
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
    have hreal : (∏ i : Fin m, (x i : ℂ) ^ s i) = ((∏ i : Fin m, x i ^ s i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod_univ, hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hP_im_zero_eval : ∀ x : RV m, MvPolynomial.eval x P_im = 0 := by
    intro x
    rw [hP_im_eval, detPolyC_eval]
    have hH : (∑ i : Fin m, (x i : ℂ) • A i).IsHermitian := by
      have h1 : ∀ i : Fin m, ((x i : ℂ) • A i).IsHermitian := by
        intro i
        change ((x i : ℂ) • A i)ᴴ = (x i : ℂ) • A i
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hA i).isHermitian.eq]
      change (∑ i : Fin m, (x i : ℂ) • A i)ᴴ = ∑ i : Fin m, (x i : ℂ) • A i
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl (fun i _ => h1 i)
    have hconj : star (∑ i : Fin m, (x i : ℂ) • A i).det = (∑ i : Fin m, (x i : ℂ) • A i).det := by
      rw [← Matrix.det_conjTranspose, hH.eq]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hP_im_zero : P_im = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [hP_im_zero_eval, map_zero]
  have hcoeff_im : ∀ s ∈ (detPolyC A).support, ((detPolyC A).coeff s).im = 0 := by
    intro s hs
    have h0 := congrArg (fun q : Multi m => q.coeff s) hP_im_zero
    dsimp [P_im] at h0
    rw [MvPolynomial.coeff_sum] at h0
    change ∑ x ∈ (detPolyC A).support, (MvPolynomial.monomial x ((detPolyC A).coeff x).im).coeff s = 0 at h0
    rw [Finset.sum_eq_single s] at h0
    · simpa [MvPolynomial.coeff_monomial] using h0
    · intro t _ hts; simp [MvPolynomial.coeff_monomial, hts]
    · intro hnot; exact (hnot hs).elim
  rw [← detPolyC_eval]
  unfold detPoly
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro s hs
  rw [MvPolynomial.eval₂_monomial]
  have hprod_univ : s.prod (fun i e => z i ^ e) = ∏ i : Fin m, z i ^ s i :=
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
  rw [hprod_univ]
  congr 1
  apply Complex.ext
  · simp
  · simp [hcoeff_im s hs]

private lemma detPoly_realStable {d m : ℕ} (hm : 0 < m) (A : Fin m → Mat d)
    (hA : ∀ i, (A i).PosSemidef) (hsum : (∑ i, A i) = 1) :
    realStable (detPoly A) := by
  intro z hz
  rw [detPoly_eval₂ A hA z]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let ymin : ℝ := (Finset.univ : Finset (Fin m)).inf' hne (fun i => (z i).im)
  have hymin_pos : 0 < ymin := by
    rw [Finset.lt_inf'_iff]
    intro i _; exact hz i
  apply neverZero18 (b := 1)
  intro v hv
  rw [one_mul, Matrix.sum_mulVec, dotProduct_sum, Complex.im_sum]
  have hterm : ∀ i : Fin m,
      ymin * (star v ⬝ᵥ (A i).mulVec v).re ≤ (star v ⬝ᵥ (z i • A i).mulVec v).im := by
    intro i
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp ((hA i).dotProduct_mulVec_nonneg v)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_im, ← him, mul_zero, zero_add]
    have hle : ymin ≤ (z i).im := Finset.inf'_le (fun k => (z k).im) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right hle hre
  have hsum_ge : ymin * (∑ i : Fin m, (star v ⬝ᵥ (A i).mulVec v).re) ≤
      ∑ i : Fin m, (star v ⬝ᵥ (z i • A i).mulVec v).im := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hterm i)
  have hsum_id : (∑ i : Fin m, (star v ⬝ᵥ (A i).mulVec v).re) = ∑ k : Fin d, Complex.normSq (v k) := by
    rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hv_pos : 0 < ∑ k : Fin d, Complex.normSq (v k) := by
    have hex : ∃ k : Fin d, v k ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨k, hk⟩
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk)
      (Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (v a)) (Finset.mem_univ k))
  rw [hsum_id] at hsum_ge
  exact lt_of_lt_of_le (mul_pos hymin_pos hv_pos) hsum_ge

private lemma detPoly_isAbove {d m : ℕ} (A : Fin m → Mat d)
    (hA : ∀ i, (A i).PosSemidef) (hsum : (∑ i, A i) = 1) {t : ℝ} (ht : 0 < t) :
    isAbove (detPoly A) (fun _ => t) := by
  intro u hu
  have hval : (valR (detPoly A) ((fun _ => t) + u) : ℂ) =
      (∑ i : Fin m, ((t + u i : ℝ) : ℂ) • A i).det := by
    unfold valR
    rw [← evalReal35, detPoly_eval₂ A hA]
    rfl
  have hM_eq : (∑ i : Fin m, ((t + u i : ℝ) : ℂ) • A i) =
      (t : ℂ) • (1 : Mat d) + ∑ i : Fin m, (u i : ℂ) • A i := by
    have h1 : ∀ i : Fin m, ((t + u i : ℝ) : ℂ) • A i = (t : ℂ) • A i + (u i : ℂ) • A i := by
      intro i; rw [Complex.ofReal_add, add_smul]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum, hsum]
  have hpd : ((t : ℂ) • (1 : Mat d) + ∑ i : Fin m, (u i : ℂ) • A i).PosDef := by
    have h1 : ((t : ℂ) • (1 : Mat d)).PosDef :=
      Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨ht, rfl⟩)
    have h2 : (∑ i : Fin m, (u i : ℂ) • A i).PosSemidef :=
      posSemidef_finset_sum_smul Finset.univ u (fun i _ => hu i) A (fun i _ => hA i)
    exact h1.add_posSemidef h2
  have hdet_pos : 0 < ((t : ℂ) • (1 : Mat d) + ∑ i : Fin m, (u i : ℂ) • A i).det := hpd.det_pos
  rw [← hM_eq, ← hval] at hdet_pos
  exact (Complex.pos_iff.mp hdet_pos).1

private lemma hasDerivAt_det_one_add_smul {d : ℕ} (M : Mat d) :
    HasDerivAt (fun s : ℂ => ((1 : Mat d) + s • M).det) (trace M) 0 := by
  have hdet_eq : (fun s : ℂ => ((1 : Mat d) + s • M).det) =
      fun s : ℂ => ∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin d, ((if σ k = k then (1 : ℂ) else 0) + s * M (σ k) k) := by
    funext s
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
  rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      HasDerivAt (fun s : ℂ => (Equiv.Perm.sign σ : ℂ) *
        ∏ k : Fin d, ((if σ k = k then (1 : ℂ) else 0) + s * M (σ k) k))
        (if σ = 1 then trace M else 0) 0 := by
    intro σ
    have hprod := hasDerivAt_finset_prod Finset.univ
      (fun k (s : ℂ) => (if σ k = k then (1 : ℂ) else 0) + s * M (σ k) k)
      (fun k => M (σ k) k) (0 : ℂ)
      (fun k _ => by
        simpa [one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const (M (σ k) k)).const_add
          (if σ k = k then (1 : ℂ) else 0))
    have hmul := hprod.const_mul (Equiv.Perm.sign σ : ℂ)
    convert hmul using 1
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
        Equiv.Perm.coe_one, id_eq, zero_mul, add_zero, Finset.prod_const_one]
      rfl
    · simp only [hσ, ↓reduceIte]
      symm
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero
      intro k _
      have hex : ∃ a : Fin d, a ≠ k ∧ σ a ≠ a := by
        have hne_id : ∃ b : Fin d, σ b ≠ b := by
          by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
        rcases hne_id with ⟨b, hb⟩
        by_cases hbk : b = k
        · subst hbk
          refine ⟨σ b, hb, fun h => hb (σ.injective h)⟩
        · exact ⟨b, hbk, hb⟩
      rcases hex with ⟨a, hak, hσa⟩
      have h0 : (∏ j ∈ Finset.univ.erase k, ((if σ j = j then (1 : ℂ) else 0) + 0 * M (σ j) j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hak, Finset.mem_univ a⟩) (by simp [hσa])
      rw [h0, zero_mul]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  simpa using hsum

private lemma detPoly_barrier_init {d m : ℕ} (A : Fin m → Mat d)
    (hA : ∀ i, (A i).PosSemidef) (hsum : (∑ i, A i) = 1) {t : ℝ} (ht : 0 < t) (i : Fin m) :
    barrier (detPoly A) i (fun _ => t) = (trace (A i)).re / t := by
  have hval_t : valR (detPoly A) (fun _ => t) = t ^ d := by
    apply Complex.ofReal_injective
    unfold valR
    rw [← evalReal35, detPoly_eval₂ A hA, ← Finset.smul_sum, hsum, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin, mul_one, Complex.ofReal_pow]
  have hpderiv_t : valR (MvPolynomial.pderiv i (detPoly A)) (fun _ => t) =
      t ^ d * ((trace (A i)).re / t) := by
    have h1 := ((linearSlice14 i (fun _ => (t : ℂ)) (detPoly A)).hasDerivAt (t : ℂ))
    have hfun : (fun s : ℂ => (linearSlice14 i (fun _ => (t : ℂ)) (detPoly A)).eval s) =
        (fun s : ℂ => ((t : ℂ) • (1 : Mat d) + (s - (t : ℂ)) • A i).det) := by
      funext s
      rw [sliceEval14, detPoly_eval₂ A hA]
      congr 1
      have hsum_upd : (∑ k : Fin m, Function.update (fun _ : Fin m => (t : ℂ)) i s k • A k) =
          (∑ k : Fin m, (t : ℂ) • A k) + (s - (t : ℂ)) • A i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have herase : (∑ k ∈ Finset.univ.erase i, Function.update (fun _ : Fin m => (t : ℂ)) i s k • A k) =
            ∑ k ∈ Finset.univ.erase i, (t : ℂ) • A k := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [herase, Function.update_self]
        rw [sub_smul]
        abel
      rw [hsum_upd, ← Finset.smul_sum, hsum]
    have h2 : HasDerivAt (fun s : ℂ => ((t : ℂ) • (1 : Mat d) + (s - (t : ℂ)) • A i).det)
        ((t : ℂ) ^ d * (trace (A i) / (t : ℂ))) (t : ℂ) := by
      have hscale : (fun s : ℂ => ((t : ℂ) • (1 : Mat d) + (s - (t : ℂ)) • A i).det) =
          (fun s : ℂ => (t : ℂ) ^ d * ((1 : Mat d) + ((s - (t : ℂ)) / (t : ℂ)) • A i).det) := by
        funext s
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        have hmat : (t : ℂ) • (1 : Mat d) + (s - (t : ℂ)) • A i =
            (t : ℂ) • ((1 : Mat d) + ((s - (t : ℂ)) / (t : ℂ)) • A i) := by
          rw [smul_add, smul_smul, mul_div_cancel₀ _ htC]
        rw [hmat, Matrix.det_smul, Fintype.card_fin]
      rw [hscale]
      let g : ℂ → ℂ := fun s => (s - (t : ℂ)) / (t : ℂ)
      have hinner : HasDerivAt g (1 / (t : ℂ)) (t : ℂ) :=
        ((hasDerivAt_id (t : ℂ)).sub_const (t : ℂ)).div_const (t : ℂ)
      have h0eq : g (t : ℂ) = 0 := by simp [g]
      have hdet0 : HasDerivAt (fun s : ℂ => ((1 : Mat d) + s • A i).det) (trace (A i)) (g (t : ℂ)) :=
        h0eq.symm ▸ hasDerivAt_det_one_add_smul (A i)
      have hcomp := hdet0.comp (t : ℂ) hinner
      simpa [Function.comp_def, g, div_eq_mul_inv] using hcomp.const_mul ((t : ℂ) ^ d)
    rw [hfun] at h1
    have heqC := h1.unique h2
    rw [sliceDeriv14, sliceReal35, Function.update_eq_self] at heqC
    have hre := congrArg Complex.re heqC
    have hreal_pow : ((t : ℂ) ^ d) = ((t ^ d : ℝ) : ℂ) := by norm_cast
    rw [hreal_pow, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.div_ofReal_re] at hre
    exact hre
  unfold barrier
  rw [hpderiv_t, hval_t]
  have htd : t ^ d ≠ 0 := pow_ne_zero d ht.ne'
  field_simp [htd]

private lemma foldr_pderiv_eq_varAct {m : ℕ} (l : List (Fin m)) (q : Multi m) (y : Vec m) :
    MvPolynomial.eval₂ Complex.ofRealHom y (l.foldr (fun j r => r - MvPolynomial.pderiv j r) q) =
      l.foldr varAct (fun w => MvPolynomial.eval₂ Complex.ofRealHom w q) y := by
  induction l generalizing y with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, varAct]
    let Q := l.foldr (fun k r => r - MvPolynomial.pderiv k r) q
    have hfun : (fun t : ℂ => l.foldr varAct (fun w => MvPolynomial.eval₂ Complex.ofRealHom w q)
        (y + Pi.single j t)) =
        (fun t : ℂ => (linearSlice14 j y Q).eval (y j + t)) := by
      funext t
      rw [← ih, sliceEval14]
      congr 1; funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [hfun, ← ih]
    have hderiv : HasDerivAt (fun t : ℂ => (linearSlice14 j y Q).eval (y j + t))
        ((linearSlice14 j y Q).derivative.eval (y j)) 0 := by
      have h0eq : y j + (0 : ℂ) = y j := add_zero _
      have hpoly : HasDerivAt (fun x : ℂ => (linearSlice14 j y Q).eval x)
          ((linearSlice14 j y Q).derivative.eval (y j)) (y j + (0 : ℂ)) :=
        h0eq.symm ▸ (linearSlice14 j y Q).hasDerivAt (y j)
      have h1 := hpoly.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add (y j))
      simpa [Function.comp_def] using h1
    rw [hderiv.deriv, sliceDeriv14, sliceEval14, Function.update_eq_self, MvPolynomial.eval₂_sub]

private lemma mixed_maxroot_bound {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (A : Fin m → Mat d) (ε : ℝ) (hε : 0 < ε)
    (hA : ∀ i, (A i).PosSemidef) (hsum : (∑ i, A i) = 1)
    (htr : ∀ i, (trace (A i)).re ≤ ε) :
    ∃ r : ℝ, maxroot (mixed A) r ∧ r ≤ (1 + Real.sqrt ε) ^ 2 := by
  let t : ℝ := Real.sqrt ε + ε
  let δ : ℝ := 1 + Real.sqrt ε
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have ht_pos : 0 < t := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hε_t : ε / t = 1 - 1 / δ := by
    have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    dsimp [t, δ]
    field_simp [ht_pos.ne', hδ_pos.ne']
    nlinarith
  have ht_add_δ : t + δ = (1 + Real.sqrt ε) ^ 2 := by
    have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    dsimp [t, δ]; nlinarith
  have hind : ∀ (l : List (Fin m)), l.Nodup →
      let pl := l.foldr (fun j q => q - MvPolynomial.pderiv j q) (detPoly A)
      let zl : RV m := fun k => if k ∈ l then t + δ else t
      realStable pl ∧ isAbove pl zl ∧ ∀ i, barrier pl i zl ≤ 1 - 1 / δ := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.foldr_nil, List.not_mem_nil, ↓reduceIte]
      refine ⟨detPoly_realStable hm A hA hsum, detPoly_isAbove A hA hsum ht_pos, fun i => ?_⟩
      rw [detPoly_barrier_init A hA hsum ht_pos i, ← hε_t]
      exact div_le_div_of_nonneg_right (htr i) ht_pos.le
    | cons j l ih =>
      intro hnodup
      rw [List.nodup_cons] at hnodup
      obtain ⟨hj_not, hlnodup⟩ := hnodup
      obtain ⟨hrs, hab, hbar⟩ := ih hlnodup
      let pl := l.foldr (fun k q => q - MvPolynomial.pderiv k q) (detPoly A)
      let zl : RV m := fun k => if k ∈ l then t + δ else t
      have hzl_eq : (fun k => if k ∈ j :: l then t + δ else t) = zl + Pi.single j δ := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [zl, hj_not]
        · simp [zl, hkj]
      rw [List.foldr_cons, hzl_eq]
      have hbarj_lt : barrier pl j zl < 1 := by
        have := hbar j
        have : 0 < 1 / δ := div_pos one_pos hδ_pos
        linarith
      refine ⟨realStable_pderiv_sub hrs j,
        isAbove_add_nonneg (prove_claim_25_local m pl zl j hrs hab hbarj_lt)
          (fun k => by
            by_cases hk : k = j
            · subst hk; simp [hδ_pos.le]
            · simp [hk]),
        fun i => ?_⟩
      exact (prove_claim_26_local m pl zl j δ hrs hab hδ_pos (hbar j) i).2.trans (hbar i)
  obtain ⟨_, hab_all, _⟩ := hind (List.finRange m) (List.nodup_finRange m)
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨a, ha⟩ := prove_claim_18 (d' + 1) m A hA
  have hmax : maxroot (mixed A) (a (Fin.last d')) := atLast ha
  refine ⟨a (Fin.last d'), hmax, ?_⟩
  by_contra hgt
  push Not at hgt
  have hroot0 : mixed A (a (Fin.last d') : ℂ) = 0 := hmax.1
  have hmix_eq : mixed A (a (Fin.last d') : ℂ) =
      (valR ((List.finRange m).foldr (fun j q => q - MvPolynomial.pderiv j q) (detPoly A))
        (fun _ => a (Fin.last d')) : ℂ) := by
    rw [prove_claim_21 (d' + 1) m A hA hsum]
    have h1 := foldr_pderiv_eq_varAct (List.finRange m) (detPoly A) (fun _ => (a (Fin.last d') : ℂ))
    have hfun : (fun w : Vec m => MvPolynomial.eval₂ Complex.ofRealHom w (detPoly A)) =
        (fun w : Vec m => (∑ i, w i • A i).det) := funext (detPoly_eval₂ A hA)
    rw [hfun] at h1
    rw [← h1]
    exact evalReal35 _ _
  have hpos : 0 < valR ((List.finRange m).foldr (fun j q => q - MvPolynomial.pderiv j q) (detPoly A))
      (fun _ => a (Fin.last d')) := by
    have hzl : (fun k : Fin m => if k ∈ List.finRange m then t + δ else t) =
        fun _ => (1 + Real.sqrt ε) ^ 2 := by
      funext k; simp [List.mem_finRange, ht_add_δ]
    rw [hzl] at hab_all
    have hdiff : (fun _ : Fin m => a (Fin.last d')) =
        (fun _ : Fin m => (1 + Real.sqrt ε) ^ 2) +
        (fun _ : Fin m => a (Fin.last d') - (1 + Real.sqrt ε) ^ 2) := by
      funext k; simp only [Pi.add_apply]; ring
    rw [hdiff]
    exact hab_all _ (fun _ => sub_nonneg.mpr hgt.le)
  rw [hmix_eq] at hroot0
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hroot0)

private lemma opBound_of_maxroot_charF {d : ℕ} {M : Mat (d + 1)} (hM : M.PosSemidef)
    {r R : ℝ} (hmax : maxroot (charF M) r) (hrR : r ≤ R) (hR0 : 0 ≤ R) :
    opBound M R := by
  have hH : M.IsHermitian := hM.isHermitian
  let U : Mat (d + 1) := (hH.eigenvectorUnitary : Mat (d + 1))
  let μ : Fin (d + 1) → ℝ := hH.eigenvalues
  have hU_mul : Uᴴ * U = 1 := by
    change star (hH.eigenvectorUnitary : Mat (d + 1)) * (hH.eigenvectorUnitary : Mat (d + 1)) = 1
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := by
    change (hH.eigenvectorUnitary : Mat (d + 1)) * star (hH.eigenvectorUnitary : Mat (d + 1)) = 1
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal (fun k => (μ k : ℂ)) * Uᴴ := by
    have h := hH.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hμ_bound : ∀ k : Fin (d + 1), 0 ≤ μ k ∧ μ k ≤ R := by
    intro k
    refine ⟨hM.eigenvalues_nonneg k, (hmax.2 (μ k) ?_).trans hrR⟩
    unfold charF
    have hfac : ((μ k : ℂ) • (1 : Mat (d + 1)) - M) =
        U * Matrix.diagonal (fun j => (μ k : ℂ) - (μ j : ℂ)) * Uᴴ := by
      rw [hspec]
      have h1 : (μ k : ℂ) • (1 : Mat (d + 1)) = U * Matrix.diagonal (fun _ => (μ k : ℂ)) * Uᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul']
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), mul_zero, zero_mul]
  intro x hx
  let y : Vec (d + 1) := Uᴴ.mulVec x
  have hnorm_re : ∀ w : Vec (d + 1), (star w ⬝ᵥ w).re = ∑ i, Complex.normSq (w i) := by
    intro w
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hU_norm : ∀ v : Vec (d + 1), ∑ i, Complex.normSq ((U.mulVec v) i) = ∑ i, Complex.normSq (v i) := by
    intro v
    have hdot : star (U.mulVec v) ⬝ᵥ U.mulVec v = star v ⬝ᵥ v := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_mul, Matrix.vecMul_one]
    rw [← hnorm_re, hdot, hnorm_re]
  have hy_norm : ∑ k, Complex.normSq (y k) = 1 := by
    have hUh_norm : ∑ k, Complex.normSq (y k) = ∑ i, Complex.normSq (x i) := by
      have hdot : star y ⬝ᵥ y = star x ⬝ᵥ x := by
        dsimp [y]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hU_mul', Matrix.vecMul_one]
      rw [← hnorm_re, hdot, hnorm_re]
    rw [hUh_norm, hx]
  have hMx : M.mulVec x = U.mulVec (fun k => (μ k : ℂ) * y k) := by
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    funext k
    simp [y, Matrix.mulVec_diagonal]
  rw [hMx, hU_norm]
  have hle : ∑ k : Fin (d + 1), Complex.normSq ((μ k : ℂ) * y k) ≤ R ^ 2 := by
    calc ∑ k : Fin (d + 1), Complex.normSq ((μ k : ℂ) * y k)
        = ∑ k : Fin (d + 1), (μ k) ^ 2 * Complex.normSq (y k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [map_mul, Complex.normSq_ofReal, sq]
      _ ≤ ∑ k : Fin (d + 1), R ^ 2 * Complex.normSq (y k) := by
          apply Finset.sum_le_sum
          intro k _
          have hμ2 : (μ k) ^ 2 ≤ R ^ 2 := by
            nlinarith [(hμ_bound k).1, (hμ_bound k).2]
          exact mul_le_mul_of_nonneg_right hμ2 (Complex.normSq_nonneg _)
      _ = R ^ 2 * ∑ k : Fin (d + 1), Complex.normSq (y k) := by rw [← Finset.mul_sum]
      _ = R ^ 2 := by rw [hy_norm, mul_one]
  exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq hR0])

theorem solution : Audit.A2568.claim_6 := by
  intro d m ε n v p hd hm hε hp_pos hp_sum hI htr
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hweights : weights p := ⟨hp_pos, hp_sum⟩
  have hn_pos : ∀ i : Fin m, 0 < n i := by
    intro i
    by_contra h0
    have hi0 : n i = 0 := by omega
    have hs := hp_sum i
    have : IsEmpty (Fin (n i)) := hi0 ▸ Fin.isEmpty
    simp at hs
  let A : Fin m → Mat (d' + 1) := fun i => ∑ j : Fin (n i), (p i j : ℂ) • outerM (v i j)
  have hA_psd : ∀ i, (A i).PosSemidef := fun i =>
    posSemidef_finset_sum_smul Finset.univ (p i) (fun j _ => (hp_pos i j).le)
      (fun j => outerM (v i j)) (fun j _ => outerM_posSemidef _)
  have hA_tr : ∀ i, (trace (A i)).re ≤ ε := by
    intro i
    have htr_eq : (trace (A i)).re = ∑ j : Fin (n i), p i j * ∑ k, Complex.normSq (v i j k) := by
      dsimp [A]
      rw [Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      congr 1
      unfold trace Matrix.diag outerM
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [htr_eq]
    exact htr i
  -- Step 1: Interlacing family yields a leaf s with maxroot (leaf s) ≤ maxroot (mixed A)
  have hfam : family d' n (leaf v p) := leaf_family n v p hweights
  obtain ⟨s, r_leaf, r_sum, hmax_leaf, hmax_sum, hr_le⟩ :=
    prove_claim_11 d' m n (leaf v p) hn_pos hfam
  have hsum_eq : (fun z : ℂ => ∑ t : ChoiceAt n, leaf v p t z) = mixed A :=
    funext (prove_claim_16 (d' + 1) m n v p hweights)
  rw [hsum_eq] at hmax_sum
  -- Step 2: Barrier bound yields maxroot (mixed A) ≤ (1 + √ε)^2
  obtain ⟨r_mix, hmax_mix, hmix_le⟩ := mixed_maxroot_bound hd hm A ε hε hA_psd hI hA_tr
  have hr_sum_eq : r_sum = r_mix :=
    le_antisymm (hmax_mix.2 r_sum hmax_sum.1) (hmax_sum.2 r_mix hmax_mix.1)
  -- Step 3: Transfer maxroot from leaf v p s to charF (∑ i, outerM (v i (s i)))
  let M : Mat (d' + 1) := ∑ i : Fin m, outerM (v i (s i))
  have hM_psd : M.PosSemidef :=
    posSemidef_finset_sum_smul Finset.univ (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      (fun i => outerM (v i (s i))) (fun i _ => outerM_posSemidef _)
    |> fun h => by simpa [M] using h
  have hprod_ne : (∏ i : Fin m, (p i (s i) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _; exact_mod_cast (hp_pos i (s i)).ne'
  have hmax_M : maxroot (charF M) r_leaf := by
    constructor
    · have h0 := hmax_leaf.1
      unfold leaf at h0
      exact (mul_eq_zero.mp h0).resolve_left hprod_ne
    · intro x hx
      apply hmax_leaf.2 x
      unfold leaf
      rw [hx, mul_zero]
  refine ⟨s, opBound_of_maxroot_charF hM_psd hmax_M (by linarith) (sq_nonneg _)⟩

end Sub.S6415
