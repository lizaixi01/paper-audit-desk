import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9842

open Filter MeasureTheory Set Real
open scoped Topology Real BigOperators

def completelyR (g : ℝ → ℝ) :=
  ∀ (k : ℕ) (t : ℝ), 0 < t → DifferentiableAt ℝ (iteratedDeriv k g) t ∧
    0 ≤ (-1:ℝ)^k * iteratedDeriv k g t

def logCompletelyR (f : ℝ → ℝ) :=
  (∀ t : ℝ, 0 < t → 0 < f t ∧ DifferentiableAt ℝ (fun x => log (f x)) t) ∧
    ∀ (k : ℕ) (t : ℝ), 0 < t →
      DifferentiableAt ℝ (iteratedDeriv (k+1) (fun x => log (f x))) t ∧
      0 ≤ (-1:ℝ)^(k+1) * iteratedDeriv (k+1) (fun x => log (f x)) t

def completeOnR (I : Set ℝ) (g : ℝ → ℝ) :=
  ∀ (k : ℕ) (t : ℝ), t ∈ I → DifferentiableAt ℝ (iteratedDeriv k g) t ∧
    0 ≤ (-1:ℝ)^k * iteratedDeriv k g t

def logCompleteOnR (I : Set ℝ) (f : ℝ → ℝ) :=
  (∀ t : ℝ, t ∈ I → 0 < f t ∧ DifferentiableAt ℝ (fun x => log (f x)) t) ∧
    ∀ (k : ℕ) (t : ℝ), t ∈ I →
      DifferentiableAt ℝ (iteratedDeriv (k+1) (fun x => log (f x))) t ∧
      0 ≤ (-1:ℝ)^(k+1) * iteratedDeriv (k+1) (fun x => log (f x)) t

theorem smoothOnR {I : Set ℝ} (ho : IsOpen I) {f : ℝ → ℝ}
    (hf : ∀ (k : ℕ) (x : ℝ), x ∈ I → DifferentiableAt ℝ (iteratedDeriv k f) x)
    (n : ℕ) : ContDiffOn ℝ n f I := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro x hx
    simpa using (hf 0 x hx).continuousAt.continuousWithinAt (s := I)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨?_,by simp,ih ?_⟩
    · intro t ht
      simpa using (hf 0 t ht).differentiableWithinAt (s := I)
    intro k t ht
    rw [← iteratedDeriv_succ']
    exact hf _ _ ht

theorem higherOnR {I : Set ℝ} (ho : IsOpen I) {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiffOn ℝ n f I)
    (k : ℕ) (x : ℝ) (hx : x ∈ I) : DifferentiableAt ℝ (iteratedDeriv k f) x := by
  induction k generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    exact ((hf 1).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  | succ k ih =>
    rw [iteratedDeriv_succ']
    apply ih
    intro n
    have hd := hf (n+1)
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen ho] at hd
    exact hd.2.2

theorem forward_open (I : Set ℝ) (ho : IsOpen I) : ∀ f, logCompleteOnR I f → completeOnR I f := by
  intro f hf
  let g := fun t => log (f t)
  have hg (k : ℕ) (t : ℝ) (ht : t ∈ I) : DifferentiableAt ℝ (iteratedDeriv k g) t := by
    cases k with
    | zero => rw [iteratedDeriv_zero]; exact (hf.1 t ht).2
    | succ n => exact (hf.2 n t ht).1
  have hd : ∀ n : ℕ, ContDiffOn ℝ n f I := by
    intro n
    exact (smoothOnR ho hg n).exp.congr (fun x hx => (Real.exp_log (hf.1 x hx).1).symm)
  have he {x : ℝ} (hx : x ∈ I) : deriv f =ᶠ[𝓝 x] f * deriv g := by
    filter_upwards [ho.eventually_mem hx] with t ht
    have hh : f =ᶠ[𝓝 t] (fun s => exp (g s)) := by
      filter_upwards [ho.eventually_mem ht] with s hs using (exp_log (hf.1 s hs).1).symm
    rw [hh.deriv_eq,((hf.1 _ ht).2.hasDerivAt.exp).deriv,exp_log (hf.1 _ ht).1]
    rfl
  intro k t ht
  refine ⟨higherOnR ho hd _ _ ht,?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa using (hf.1 t ht).1.le
    | succ k =>
      have hg' : ContDiffOn ℝ k (deriv g) I := by
        apply smoothOnR ho
        intro r x hx
        rw [← iteratedDeriv_succ']
        exact hg _ _ hx
      rw [iteratedDeriv_succ',(he ht).iteratedDeriv_eq,
        iteratedDeriv_mul ((hd k).contDiffAt (ho.mem_nhds ht)) (hg'.contDiffAt (ho.mem_nhds ht)),
        Finset.mul_sum]
      apply Finset.sum_nonneg
      intro i hi
      have hik := Finset.mem_range.mp hi
      have hh := mul_nonneg (mul_nonneg (Nat.cast_nonneg (k.choose i) (α := ℝ))
        (ih i hik)) (hf.2 (k-i) t ht).2
      change 0 ≤ (k.choose i : ℝ) * _ *
        ((-1:ℝ)^(k-i+1) * iteratedDeriv (k-i+1) g t) at hh
      rw [iteratedDeriv_succ'] at hh
      have heq : (-1:ℝ)^(k+1) = (-1:ℝ)^i * (-1:ℝ)^(k-i+1) := by
        rw [← pow_add,show i+(k-i+1) = k+1 by omega]
      rw [heq]
      convert hh using 1
      ring
 
theorem lcm_complete : ∀ f : ℝ → ℝ, logCompletelyR f → completelyR f :=
  forward_open (Ioi 0) isOpen_Ioi

noncomputable def cmD (f : ℝ → ℝ) (k : ℕ) (t : ℝ) := (-1:ℝ)^k * iteratedDeriv k f t

noncomputable def stK (x u : ℝ) := (x+u)⁻¹

noncomputable def stKpow (k : ℕ) (x u : ℝ) := (stK x u)^(k+1)

noncomputable def stMoment (σ : Measure ℝ) (k : ℕ) (x : ℝ) := ∫ u, stKpow k x u ∂σ

-- Stieltjes on the positive half-line, with b≥0 and a positive
-- measure on [0,∞). A possible a/x is the mass at u=0.
def stieltjesR (f : ℝ → ℝ) :=
  ∃ (b : ℝ) (σ : Measure ℝ), 0 ≤ b ∧ (∀ᵐ u ∂σ, 0 ≤ u) ∧
    Integrable (stK 1) σ ∧ ∀ x : ℝ, 0 < x → f x = b + ∫ u, stK x u ∂σ

theorem st_pos {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) : 0 < stK x u :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg hx hu)

theorem st_bound {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    stK x u ≤ (1+x⁻¹)*stK 1 u := by
  unfold stK
  field_simp
  nlinarith

theorem st_int {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ)
    (k : ℕ) {x : ℝ} (hx : 0 < x) : Integrable (stKpow k x) σ := by
  refine (hi.const_mul ((x⁻¹)^k * (1+x⁻¹))).mono_nonneg ?_ ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold stKpow stK
    fun_prop
  · filter_upwards [hs] with u hu using (pow_pos (st_pos hx hu) (k+1)).le
  filter_upwards [hs] with u hu
  rw [stKpow,pow_succ,mul_assoc ((x⁻¹)^k)]
  have hp : stK x u ≤ x⁻¹ := inv_anti₀ hx (le_add_of_nonneg_right hu)
  exact mul_le_mul (pow_le_pow_left₀ (st_pos hx hu).le hp k) (st_bound hx hu)
    (st_pos hx hu).le (by positivity)

theorem stMoment_D {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ)
    (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (stMoment σ k) (-((k:ℝ)+1)*stMoment σ (k+1) x) x := by
  have hm (j : ℕ) (s : ℝ) : Measurable (stKpow j s) := by unfold stKpow stK; fun_prop
  have hp : 0 < (k:ℝ)+1 := by positivity
  unfold stMoment
  rw [← integral_const_mul]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := stKpow k)
    (F' := fun t u => -((k:ℝ)+1)*stKpow (k+1) t u) (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun s => (hm _ s).aestronglyMeasurable)
    (st_int hs hi k hx) (measurable_const.mul (hm (k+1) x)).aestronglyMeasurable _
    ((st_int hs hi (k+1) (half_pos hx)).const_mul ((k:ℝ)+1)) _).2
  · filter_upwards [hs] with u hu
    intro t ht
    have ht' := mem_Ioi.mp ht
    have ht0 := (half_pos hx).trans ht'
    rw [stKpow,stKpow,norm_mul,norm_neg,Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (pow_pos (st_pos ht0 hu) (k+1+1)).le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (st_pos ht0 hu).le
      (inv_anti₀ (add_pos_of_pos_of_nonneg (half_pos hx) hu) (add_le_add_left ht'.le u)) _) hp.le
  filter_upwards [hs] with u hu
  intro t ht
  have ht' := (half_pos hx).trans (mem_Ioi.mp ht)
  convert ((((hasDerivAt_id' t).add_const u).inv (by simpa using
    (add_pos_of_pos_of_nonneg ht' hu).ne')).pow (k+1)) using 1 <;> try rfl
  simp only [stKpow,stK,Pi.inv_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,
    div_eq_mul_inv]
  rw [pow_zero,one_mul,mul_inv_rev]
  ring

theorem stMoment_pos {σ : Measure ℝ} (hσ : σ ≠ 0) (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < stMoment σ k x := by
  have hp : ∀ᵐ u ∂σ, 0 < stKpow k x u := by
    filter_upwards [hs] with u hu using pow_pos (st_pos hx hu) _
  have hnn : 0 ≤ᵐ[σ] stKpow k x := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (st_int hs hi k hx)).mp he.symm
  have : (ae σ).NeBot := ae_neBot.mpr hσ
  obtain ⟨_,h1,h2⟩ := (hp.and hz).exists
  exact h1.ne' h2

theorem stMoment_lc {σ : Measure ℝ} (hσ : σ ≠ 0) (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    stMoment σ (k+1) x ^ 2 ≤ stMoment σ k x * stMoment σ (k+2) x := by
  let a := stMoment σ k x
  let b := stMoment σ (k+1) x
  have ha : 0 < a := stMoment_pos hσ hs hi k hx
  have h1 := (st_int hs hi k hx).const_mul (b^2)
  have h2 := (st_int hs hi (k+1) hx).const_mul (2*a*b)
  have h3 := (st_int hs hi (k+2) hx).const_mul (a^2)
  have hh : 0 ≤ ∫ u, b^2 * stKpow k x u - 2*a*b * stKpow (k+1) x u +
      a^2 * stKpow (k+2) x u ∂σ := by
    apply integral_nonneg_of_ae
    filter_upwards [hs] with u hu
    change 0 ≤ b^2 * stKpow k x u - 2*a*b * stKpow (k+1) x u + a^2 * stKpow (k+2) x u
    have he : 0 ≤ stK x u ^ (k+1) * (b-a*stK x u)^2 :=
      mul_nonneg (pow_nonneg (st_pos hx hu).le _) (sq_nonneg _)
    simp only [stKpow,pow_succ] at he ⊢
    nlinarith
  have h12 := h1.sub h2
  simp only [Pi.sub_def] at h12
  rw [integral_add h12 h3,integral_sub h1 h2,integral_const_mul,integral_const_mul,
    integral_const_mul] at hh
  change 0 ≤ b^2*a - 2*a*b*b + a^2*stMoment σ (k+2) x at hh
  change b^2 ≤ a*stMoment σ (k+2) x
  apply le_of_mul_le_mul_left _ ha
  linarith

noncomputable def stN (b : ℝ) (σ : Measure ℝ) (k : ℕ) (x : ℝ) :=
  (if k = 0 then b else 0) + stMoment σ k x

theorem stN_D {b : ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (stN b σ k) (-((k:ℝ)+1)*stN b σ (k+1) x) x := by
  unfold stN
  simpa only [Nat.succ_ne_zero,ite_false,zero_add] using
    (stMoment_D hs hi k hx).const_add (if k = 0 then b else 0)

theorem stN_pos {b : ℝ} (hb : 0 ≤ b) {σ : Measure ℝ} (hσ : σ ≠ 0)
    (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < stN b σ k x := add_pos_of_nonneg_of_pos (by split <;> simp [hb]) (stMoment_pos hσ hs hi k hx)

theorem stN_lc {b : ℝ} (hb : 0 ≤ b) {σ : Measure ℝ} (hσ : σ ≠ 0)
    (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    stN b σ (k+1) x ^ 2 ≤ stN b σ k x * stN b σ (k+2) x := by
  simp only [stN,Nat.succ_ne_zero,ite_false,zero_add]
  refine (stMoment_lc hσ hs hi k hx).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by split <;> simp [hb]))
    (stMoment_pos hσ hs hi _ hx).le

theorem series_pos_R {M Q : ℕ → ℝ} (hp : ∀ n, 0 < M n)
    (hc : ∀ n, M (n+1)^2 ≤ M n * M (n+2))
    (he : ∀ n : ℕ, ((n:ℝ)+1)*M (n+1) = ∑ j ∈ Finset.range (n+1), Q j * M (n-j)) :
    ∀ n, 0 ≤ Q n := by
  have hm : Monotone (fun n => M (n+1) / M n) := by
    apply monotone_nat_of_le_succ
    intro n
    apply (div_le_div_iff₀ (hp _) (hp _)).mpr
    rw [← sq,mul_comm (M (n+1+1))]
    exact hc n
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hh := he 0
      simp at hh
      apply nonneg_of_mul_nonneg_left _ (hp 0)
      exact hh ▸ (hp 1).le
    | succ n =>
      have hlo : (∑ j ∈ Finset.range (n+1), Q j * M (n+1-j)) * M (n+1) ≤
          ((n:ℝ)+1)*M (n+1)*M (n+2) := by
        rw [he n,Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hr := hm (show n-j ≤ n+1 by omega)
        have hle := (div_le_div_iff₀ (hp (n-j)) (hp (n+1))).mp hr
        rw [show n+1-j = n-j+1 by omega,mul_assoc,mul_assoc]
        rw [mul_comm (M (n-j)) (M (n+2))]
        exact mul_le_mul_of_nonneg_left hle (ih _ hj')
      have he' := he (n+1)
      rw [Finset.sum_range_succ,Nat.sub_self,Nat.cast_add,Nat.cast_one] at he'
      have h1 : 0 < M (n+1)*M (n+2) := mul_pos (hp _) (hp _)
      apply nonneg_of_mul_nonneg_left _ (hp 0)
      apply nonneg_of_mul_nonneg_left _ (hp (n+1))
      linarith [congrArg (fun t => t * M (n+1)) he']

theorem st_iter {f : ℝ → ℝ} {b : ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : Integrable (stK 1) σ) (he : ∀ t, 0 < t → f t = b + ∫ u, stK t u ∂σ)
    (n : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n f x = (-1:ℝ)^n * (n.factorial:ℝ) * stN b σ n x ∧
    DifferentiableAt ℝ (iteratedDeriv n f) x := by
  induction n generalizing x with
  | zero =>
    have heq (t) (ht : 0 < t) : f t = stN b σ 0 t := by
      simp [he t ht,stN,stMoment,stKpow]
    rw [iteratedDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,one_mul]
    refine ⟨heq _ hx,(stN_D (b := b) hs hi 0 hx).differentiableAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds hx] with t ht using heq t ht
  | succ n ih =>
    have h1 (t : ℝ) (ht : 0 < t) : iteratedDeriv (n+1) f t =
        (-1:ℝ)^(n+1) * ((n+1).factorial:ℝ) * stN b σ (n+1) t := by
      have heq : iteratedDeriv n f =ᶠ[𝓝 t] fun s => (-1:ℝ)^n * (n.factorial:ℝ) * stN b σ n s := by
        filter_upwards [eventually_gt_nhds ht] with s hu using (ih s hu).1
      rw [iteratedDeriv_succ,heq.deriv_eq,((stN_D hs hi n ht).const_mul _).deriv,
        pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    refine ⟨h1 _ hx,((stN_D (b := b) hs hi (n+1) hx).const_mul
      ((-1:ℝ)^(n+1)*((n+1).factorial:ℝ))).differentiableAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds hx] with t ht using h1 t ht

noncomputable def logCoeff (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :=
  cmD (fun u => log (f u)) (n+1) t / (n.factorial:ℝ)

theorem st_conv {f : ℝ → ℝ} (hp : ∀ t, 0 < t → 0 < f t)
    {b : ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ)
    (he : ∀ t, 0 < t → f t = b + ∫ u, stK t u ∂σ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((n:ℝ)+1)*stN b σ (n+1) x =
      ∑ j ∈ Finset.range (n+1), logCoeff f x j * stN b σ (n-j) x := by
  let g := fun t => log (f t)
  have hd (k t) (ht : 0 < t) := (st_iter hs hi he k t ht).2
  have hdc (k : ℕ) := smoothOnR (I := Ioi 0) isOpen_Ioi hd k
  have hgc (k : ℕ) : ContDiffOn ℝ k g (Ioi 0) :=
    (hdc k).log (fun t ht => (hp t ht).ne')
  have hgp : ContDiffOn ℝ n (deriv g) (Ioi 0) := by
    have h := hgc (n+1)
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at h
    exact h.2.2
  have heq : deriv f =ᶠ[𝓝 x] deriv g * f := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have ht' : DifferentiableAt ℝ f t := by simpa using hd 0 t ht
    rw [Pi.mul_apply,deriv.log ht' (hp t ht).ne',div_mul_cancel₀ _ (hp t ht).ne']
  calc
    _ = ((-1:ℝ)^(n+1) / n.factorial) * iteratedDeriv (n+1) f x := by
      rw [(st_iter hs hi he (n+1) x hx).1,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hn : (-1:ℝ)^(n+1) * (-1:ℝ)^(n+1) = 1 := by rw [← mul_pow];simp
      rw [div_mul_eq_mul_div,← mul_assoc,← mul_assoc,hn,one_mul]
      field_simp
    _ = _ := by
      rw [iteratedDeriv_succ',heq.iteratedDeriv_eq,
        iteratedDeriv_mul (hgp.contDiffAt (Ioi_mem_nhds hx)) ((hdc n).contDiffAt (Ioi_mem_nhds hx)),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      change _ = cmD g (j+1) x / (j.factorial:ℝ) * _
      rw [(st_iter hs hi he (n-j) x hx).1,cmD,iteratedDeriv_succ',Nat.cast_choose ℝ hj']
      have hsg : (-1:ℝ)^(n+1) * (-1:ℝ)^(n-j) = (-1:ℝ)^(j+1) := by
        rw [← pow_add,show n+1+(n-j) = j+1+2*(n-j) by omega,pow_add,pow_mul]
        norm_num
      field_simp
      linear_combination iteratedDeriv j (deriv g) x * stN b σ (n-j) x * hsg

theorem st_zero_measure {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (he : ∀ x, 0 < x → f x = b) : logCompletelyR f := by
  let g := fun s => log (f s)
  have hg (x) (hx : 0 < x) : g =ᶠ[𝓝 x] fun _ => log b := by
    filter_upwards [eventually_gt_nhds hx] with t ht using congrArg log (he t ht)
  constructor
  · intro x hx
    exact ⟨(he x hx).symm ▸ hb,(differentiableAt_const _).congr_of_eventuallyEq (hg x hx)⟩
  intro k t ht
  have hz (x) (hx : 0 < x) : iteratedDeriv (k+1) g x = 0 := by
    rw [(hg x hx).iteratedDeriv_eq,iteratedDeriv_const]
    simp
  have h1 : iteratedDeriv (k+1) g =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [eventually_gt_nhds ht] with x hx using hz x hx
  refine ⟨(differentiableAt_const _).congr_of_eventuallyEq h1,?_⟩
  change 0 ≤ (-1:ℝ)^(k+1) * iteratedDeriv (k+1) g t
  rw [hz _ ht,mul_zero]

def stForwardR : Prop :=
  ∀ f : ℝ → ℝ, stieltjesR f → (∃ x : ℝ, 0 < x ∧ f x ≠ 0) → logCompletelyR f

theorem st_lcm : stForwardR := by
  rintro f ⟨b,σ,hb,hs,hi,he⟩ ⟨u,hu,hfu⟩
  by_cases hσ : σ = 0
  · subst σ
    simp only [integral_zero_measure,add_zero] at he
    rw [he _ hu] at hfu
    exact st_zero_measure (lt_of_le_of_ne hb (Ne.symm hfu)) he
  have hp (x : ℝ) (hx : 0 < x) : 0 < f x := by
    rw [he _ hx]
    apply add_pos_of_nonneg_of_pos hb
    simpa [stMoment,stKpow] using stMoment_pos hσ hs hi 0 hx
  have hgd (n : ℕ) : ContDiffOn ℝ n (fun x => log (f x)) (Ioi 0) :=
    (smoothOnR (I := Ioi 0) isOpen_Ioi (fun k t ht => (st_iter hs hi he k t ht).2) n).log (fun _ ht => (hp _ ht).ne')
  refine ⟨fun t ht => ⟨hp t ht,?_⟩,?_⟩
  · simpa using higherOnR (I := Ioi 0) isOpen_Ioi hgd 0 t ht
  intro n t ht
  refine ⟨higherOnR (I := Ioi 0) isOpen_Ioi hgd _ _ ht,?_⟩
  have hh := series_pos_R (M := fun k => stN b σ k t) (Q := logCoeff f t)
    (fun k => stN_pos hb hσ hs hi k ht) (fun k => stN_lc hb hσ hs hi k ht)
    (st_conv hp hs hi he ht) n
  rw [logCoeff,le_div_iff₀ (by positivity : 0 < (n.factorial:ℝ)),zero_mul] at hh
  exact hh

-- Additional witnesses for the strict reading of §1. The two forward
-- implications below are independent of either witness.
theorem exp_lcm : logCompletelyR (fun t => exp (-t)) := by
  have hh : (fun t : ℝ => log (exp (-t))) = -id := by ext x; simp
  unfold logCompletelyR
  rw [hh]
  refine ⟨fun t _ => ⟨exp_pos _,differentiableAt_id.neg⟩,?_⟩
  intro k t _
  have he : iteratedDeriv (k+1) (-id : ℝ → ℝ) =
      fun _ => -(if k+1 = 1 then (1:ℝ) else 0) := by
    ext x
    rw [iteratedDeriv_neg,iteratedDeriv_id]
    simp
  rw [he]
  refine ⟨differentiableAt_const _,?_⟩
  cases k <;> simp

theorem exp_not_st : ¬ stieltjesR (fun t => exp (-t)) := by
  rintro ⟨b,σ,hb,hs,hi,he⟩
  have hi2 : Integrable (stK 2) σ := by
    convert st_int hs hi 0 (by norm_num : (0:ℝ) < 2) using 1
    ext x
    simp [stKpow]
  have hv : (∫ u, stK 1 u ∂σ) ≤ ∫ u, 2 * stK 2 u ∂σ := by
    apply integral_mono_ae hi (hi2.const_mul 2)
    filter_upwards [hs] with u hu
    change stK 1 u ≤ 2 * stK 2 u
    unfold stK
    field_simp
    linarith
  rw [integral_const_mul] at hv
  have hh : exp (-1) ≤ 2 * exp (-2) := by
    linarith [he 1 one_pos,he 2 (by norm_num)]
  rw [show (-1:ℝ) = 1+(-2) by norm_num,exp_add] at hh
  have := le_of_mul_le_mul_right hh (exp_pos _)
  linarith [add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]

noncomputable def twoAtoms (x : ℝ) := 1+exp (-x)

noncomputable def logisticR (x : ℝ) := 1/(1+exp x)

theorem logistic_D (x : ℝ) : HasDerivAt logisticR (-logisticR x*(1-logisticR x)) x := by
  have he := (Real.hasDerivAt_exp x).const_add 1
  convert ((hasDerivAt_const x (1:ℝ)).div he (by simpa using
    (show 1+exp x ≠ 0 by positivity))) using 1 <;> try rfl
  unfold logisticR
  field_simp
  ring

theorem twoAtoms_not_lcm : ¬ logCompletelyR twoAtoms := by
  intro h
  let g := fun x => log (twoAtoms x)
  have h1 : deriv g = fun x => -logisticR x := by
    ext x
    have hd := ((hasDerivAt_id' x).neg.exp).const_add 1
    simp only [Pi.neg_apply] at hd
    change deriv (fun s => log (1+exp (-s))) x = _
    rw [(hd.log (by simpa using (show 1+exp (-x) ≠ 0 by positivity))).deriv]
    simp only [logisticR,exp_neg]
    field_simp
    ring
  have h2 : deriv (deriv g) = fun x => logisticR x*(1-logisticR x) := by
    ext x
    rw [h1,deriv.fun_neg,(logistic_D x).deriv,neg_mul,neg_neg]
  have h3 : deriv (deriv (deriv g)) = fun x => -logisticR x*(1-logisticR x)*(1-2*logisticR x) := by
    ext x
    have hd := logistic_D x
    rw [h2]
    refine (hd.mul (hd.const_sub 1)).deriv.trans ?_
    ring
  have hv := (h.2 3 (log 2) (log_pos one_lt_two)).2
  change 0 ≤ (-1:ℝ)^(3+1:ℕ) * iteratedDeriv (3+1) g (log 2) at hv
  have hd := logistic_D (log 2)
  have hp := ((hd.neg.mul (hd.const_sub 1)).mul ((hd.const_mul 2).const_sub 1)).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,
    h3] at hv
  simp only [Pi.neg_def,Pi.mul_def] at hp
  rw [hp] at hv
  norm_num [logisticR,exp_log] at hv

def strictClassesR : Prop :=
  (∃ f : ℝ → ℝ, logCompletelyR f ∧ ¬ stieltjesR f) ∧
  (∃ f : ℝ → ℝ, (∀ t, 0 < t → 0 < f t) ∧ completelyR f ∧ ¬ logCompletelyR f)

theorem twoAtoms_cm : completelyR twoAtoms := by
  let f := fun t : ℝ => exp (-t)
  have hf : completelyR f := lcm_complete _ exp_lcm
  intro k t ht
  cases k with
  | zero =>
    rw [iteratedDeriv_zero,pow_zero,one_mul]
    exact ⟨(hf 0 t ht).1.const_add 1, (add_pos one_pos (exp_pos _)).le⟩
  | succ k =>
    have hd : deriv twoAtoms = deriv f := by
      ext x
      have h := (hasDerivAt_id' x).neg.exp
      exact (h.const_add (1:ℝ)).deriv.trans h.deriv.symm
    have hi := hf (k+1) t ht
    rw [iteratedDeriv_succ'] at hi
    rw [iteratedDeriv_succ',hd]
    exact hi

-- [REPAIR] §1, p. 1 and §6.1, p. 7. The Stieltjes class allows
-- the identically zero function, but log-complete monotonicity
-- explicitly requires positivity. We quantify over every Stieltjes
-- function and give the exact condition, including the zero case.
-- The second implication holds on the entire positive half-line and
-- on any open real interval (indeed on any open set). We include both
-- converse failures as an explicit strengthening, not a substitute for
-- either forward implication or an attribution of the examples.
def claim_1 : Prop :=
  (∀ f, stieltjesR f → (logCompletelyR f ↔ ∃ x : ℝ, 0 < x ∧ f x ≠ 0)) ∧
  (∀ f, logCompletelyR f → completelyR f) ∧
  (∀ I : Set ℝ, IsOpen I → ∀ f, logCompleteOnR I f → completeOnR I f) ∧
  strictClassesR

theorem prove_claim_1 : claim_1 := by
  refine ⟨fun f h => ⟨fun hf => ⟨1,one_pos,(hf.1 1 one_pos).1.ne'⟩,st_lcm f h⟩,
    lcm_complete,forward_open,?_⟩
  exact ⟨⟨_,exp_lcm,exp_not_st⟩,⟨twoAtoms,fun _ _ => add_pos one_pos (exp_pos _),
    twoAtoms_cm,twoAtoms_not_lcm⟩⟩

end Audit.A9842
