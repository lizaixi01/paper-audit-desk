import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11238

open MeasureTheory Filter
open scoped Topology

noncomputable def mmE1 (x : ℝ) : ℝ := ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(t * x)) / t
noncomputable def mmF (x : ℝ) := 1 - x * Real.exp x * mmE1 x

-- p power, a distortion at the array, s noise variance, r a diagonal entry.
-- [REPAIR] For s > 0, the removable ideal-array case a = 0 uses p*r/s
-- from the expectation before evaluating it by the exponential integral.
-- At s = 0 with a > 0 the normalized integrand is 1/a almost surely.
noncomputable def mmTerm (p a s r : ℝ) :=
  if a = 0 then p * r / s else if s = 0 then 1 / a else
    (1 / a) * mmF (s / (p * a * r))

noncomputable def mmGain {n : ℕ} (p a s : ℝ) (r : Fin n → ℝ) :=
  ∑ i, mmTerm p a s (r i)

noncomputable def mmRate (τ b g : ℝ) :=
  τ * Real.logb 2 (1 + g / (1 + b * g))

-- Asymptotic diagonal hypotheses, weaker than the spectral and trace
-- assumptions on the covariance. No uniform lower bound per antenna.
def MmProfile (r : (n : ℕ) → Fin n → ℝ) : Prop :=
  (∀ n i, 0 < r n i) ∧ (∃ M : ℝ, 0 < M ∧ ∀ n i, r n i ≤ M) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n ≤ ∑ i, r n i


open Filter
open scoped Topology

-- Corollary 1 evaluates the error matrix defined by the right-hand
-- sides of the two formulas in Theorem 1 (paper.tex 663, 669).
-- No assertion here that a stochastic model implies those formulas.
-- p = UE pilot power, a = UE transmit impairment, b = BS receive
-- impairment, v = BS noise variance (already squared), r = λ.
noncomputable def mmcZbar {n : ℕ} (p a b v : ℝ)
    (R S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (p * (1 + a)) • R + (p * b) • Matrix.diagonal (Matrix.diag R) + S + v • 1

noncomputable def mmcC {n : ℕ} (p a b v : ℝ)
    (R S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  R - (p • R) * (mmcZbar p a b v R S)⁻¹ * R

-- [REPAIR] We include zero power when the noise variance is positive.
-- The inverse and the displayed fraction are undefined if both vanish.
-- r > 0 follows from the paper's strictly positive diagonal assumption.
def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (r a b v : ℝ), 0 < r → 0 ≤ a → 0 ≤ b → 0 ≤ v →
    let I : Matrix (Fin n) (Fin n) ℂ := 1
    (∀ p : ℝ, 0 ≤ p → (0 < p ∨ 0 < v) → mmcC p a b v (r • I) 0 =
      (r * (1 - p * r / (p * r * (1 + a + b) + v))) • I) ∧
    Tendsto (fun p : ℝ => mmcC p a b v (r • I) 0) atTop
      (𝓝 ((r * (1 - 1 / (1 + a + b))) • I))

theorem prove_claim_1 : claim_1 := by
  intro n _hn r a b v hr ha hb hv
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  have hfin (p : ℝ) (hp : 0 ≤ p) (hpv : 0 < p ∨ 0 < v) :
      mmcC p a b v (r • I) 0 =
        (r * (1 - p * r / (p * r * (1 + a + b) + v))) • I := by
    have hz : mmcZbar p a b v (r • I) 0 = (p * r * (1 + a + b) + v) • I := by
      simp only [mmcZbar, I, Matrix.diag_smul, Matrix.diag_one, Matrix.diagonal_smul,
        Matrix.diagonal_one', add_zero, smul_smul, ← add_smul]
      congr 1
      ring
    have hd : 0 < p * r * (1 + a + b) + v := by
      rcases hpv with hp' | hv' <;> positivity
    have hinv : (mmcZbar p a b v (r • I) 0)⁻¹ = (p * r * (1 + a + b) + v)⁻¹ • I := by
      apply Matrix.inv_eq_right_inv
      rw [hz, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
      exact one_mul _
    rw [mmcC, hinv]
    simp only [I, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← sub_smul]
    congr 1
    ring
  refine ⟨hfin, ?_⟩
  have hnoise : Tendsto (fun p : ℝ => v / (p * r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hr)
  have hden : Tendsto (fun p : ℝ => 1 + a + b + v / (p * r)) atTop (𝓝 (1 + a + b)) := by
    simpa only [add_zero] using hnoise.const_add (1 + a + b)
  have hquot : Tendsto (fun p : ℝ => 1 / (1 + a + b + v / (p * r))) atTop
      (𝓝 (1 / (1 + a + b))) :=
    tendsto_const_nhds.div hden (by positivity)
  refine (((hquot.const_sub 1).const_mul r).smul (tendsto_const_nhds (x := I))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have hpr := (mul_pos hp hr).ne'
  rw [hfin p hp.le (Or.inl hp), ← mul_div_mul_left (1 : ℝ) (1 + a + b + v / (p * r)) hpr,
    mul_one, mul_add (p * r) (1 + a + b), mul_div_cancel₀ _ hpr]

-- Corollaries 2 and 3 concern the explicit UPPER BOUNDS of lines
-- 878-886, not the values of the actual Shannon capacities. The two
-- directions differ by the assignment of transmitter and receiver.
-- [REPAIR] τ is the data/coherence time ratio. It is fixed when taking
-- each limit. We allow any nonnegative real ratio. The antenna count,
-- fixed power and channel diagonal are positive as in the model.
-- For the fixed-size limit we only need positive diagonal entries.
-- For the growing array we allow any MmProfile: the operator norm bounds
-- each diagonal, and the positive liminf of trace/N gives the eventual
-- linear lower bound. These are the standing assumptions at lines 560-565.
-- No hypothesis of convergence of a per-antenna average is needed.
-- [REPAIR] The displayed expression for G divides by the BS coefficient
-- a and evaluates E1 at s/(p*a*r), requiring positive a and noise s.
-- mmTerm additionally extends either one to zero by the underlying
-- integral at lines 1516-1521. When both vanish its denominator is zero.
-- With a zero limiting denominator in lines 897-898 or 913-914, the
-- limiting rate diverges for positive τ. A zero data fraction gives zero.
def MmLimits (τ a b s : ℝ) : Prop :=
  (∀ (n : ℕ), 0 < n → ∀ r : Fin n → ℝ, (∀ i, 0 < r i) →
    Tendsto (fun p => mmRate τ b (mmGain p a s r)) atTop
      (if τ = 0 then 𝓝 0 else if a = 0 ∧ b = 0 then atTop else
       𝓝 (τ * Real.logb 2 (1 + (n:ℝ)/(a + b*n))))) ∧
  (∀ p : ℝ, 0 < p → ∀ r : (n : ℕ) → Fin n → ℝ, MmProfile r →
    Tendsto (fun n => mmRate τ b (mmGain p a s (r n))) atTop
      (if τ = 0 then 𝓝 0 else if b = 0 then atTop else
       𝓝 (τ * Real.logb 2 (1 + 1/b))))

-- Corollary 2: BS transmission, UE reception, downlink data slots.
def claim_2 : Prop :=
  ∀ (κtBS κrUE σUE2 τDL : ℝ), 0 ≤ κtBS → 0 ≤ κrUE → 0 ≤ σUE2 →
    (0 < κtBS ∨ 0 < σUE2) → 0 ≤ τDL → MmLimits τDL κtBS κrUE σUE2

-- Corollary 3: UE transmission, BS reception, uplink data slots.
def claim_3 : Prop :=
  ∀ (κtUE κrBS σBS2 τUL : ℝ), 0 ≤ κtUE → 0 ≤ κrBS → 0 ≤ σBS2 →
    (0 < κrBS ∨ 0 < σBS2) → 0 ≤ τUL → MmLimits τUL κrBS κtUE σBS2

private theorem mmi_mass {x : ℝ} (hx : 0 < x) (c : ℝ) :
    x * Real.exp x * (∫ t in Set.Ioi c, Real.exp (-x * t)) =
      Real.exp (x - x * c) := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hx), sub_eq_add_neg, Real.exp_add,
    neg_mul, neg_div_neg_eq]
  field_simp

theorem mm_int {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    d / (1+d) * Real.exp (-(x*d)) ≤ mmF x ∧ mmF x ≤ 1 := by
  let f := fun t : ℝ => Real.exp (-x * t)
  let g := fun t : ℝ => f t / t
  have hf : IntegrableOn f (Set.Ioi 1) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) _
  have hf0 (t : ℝ) : 0 ≤ f t := (Real.exp_pos _).le
  have hg0 (t : ℝ) (ht : t ∈ Set.Ioi (1 : ℝ)) : 0 ≤ g t :=
    div_nonneg (hf0 t) (zero_le_one.trans (Set.mem_Ioi.mp ht).le)
  have hgf (t : ℝ) (ht : t ∈ Set.Ioi (1 : ℝ)) : g t ≤ f t :=
    div_le_self (hf0 t) (Set.mem_Ioi.mp ht).le
  have hg : IntegrableOn g (Set.Ioi 1) := by
    refine Integrable.mono_nonneg hf ?_ ?_ ?_
    · exact (show Measurable g by unfold g f; fun_prop).aestronglyMeasurable
    · exact (ae_restrict_mem measurableSet_Ioi).mono hg0
    · exact (ae_restrict_mem measurableSet_Ioi).mono hgf
  have he : mmE1 x = ∫ t in Set.Ioi 1, g t := by
    simp only [mmE1, g, f, neg_mul, mul_comm _ x]
  have hpos : 0 ≤ x * Real.exp x := mul_nonneg hx.le (Real.exp_pos x).le
  unfold mmF
  rw [he]
  refine ⟨?_, sub_le_self _ (mul_nonneg hpos (setIntegral_nonneg measurableSet_Ioi hg0))⟩
  have hmass : x * Real.exp x * (∫ t in Set.Ioi 1, f t) = 1 := by
    simpa only [mul_one, sub_self, Real.exp_zero] using mmi_mass hx 1
  have hsub : Set.Ioi (1+d) ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi (le_add_of_nonneg_right hd.le)
  have hfg : IntegrableOn (fun t => f t - g t) (Set.Ioi 1) := hf.sub hg
  calc
    _ = x * Real.exp x * (∫ t in Set.Ioi (1+d), d / (1+d) * f t) := by
      rw [integral_const_mul, mul_left_comm, show x * Real.exp x *
        (∫ t in Set.Ioi (1+d), f t) = Real.exp (x - x * (1+d)) from mmi_mass hx (1+d)]
      rw [show x - x * (1+d) = -(x*d) by ring]
    _ ≤ x * Real.exp x * (∫ t in Set.Ioi (1+d), f t - g t) := by
      apply mul_le_mul_of_nonneg_left _ hpos
      refine setIntegral_mono_on (Integrable.const_mul (hf.mono_set hsub) _)
        (hfg.mono_set hsub) measurableSet_Ioi ?_
      intro t ht
      apply le_sub_comm.mpr
      have hp : 0 < 1 + d := by positivity
      calc
        g t ≤ f t / (1+d) := div_le_div_of_nonneg_left (hf0 t) hp (Set.mem_Ioi.mp ht).le
        _ = f t - d / (1+d) * f t := by field_simp; ring
    _ ≤ x * Real.exp x * (∫ t in Set.Ioi 1, f t - g t) := by
      apply mul_le_mul_of_nonneg_left _ hpos
      refine setIntegral_mono_set hfg ?_ (Eventually.of_forall fun _ ht => hsub ht)
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => sub_nonneg.mpr (hgf t ht)
    _ = _ := by rw [integral_sub hf hg, mul_sub, hmass]

theorem mm_rate_fin {α : Type} {l : Filter α} {g : α → ℝ} {τ b a : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 ≤ b) (hg : Tendsto g l (𝓝 ((n : ℝ) / a))) :
    Tendsto (fun i => mmRate τ b (g i)) l
      (𝓝 (τ * Real.logb 2 (1 + (n : ℝ) / (a + b * n)))) := by
  have hr : Tendsto (fun i => g i / (1 + b * g i)) l (𝓝 ((n : ℝ) / (a + b * n))) := by
    rw [← div_div_div_cancel_right₀ ha.ne' (n : ℝ) (a + b * n), add_div,
      div_self ha.ne', mul_div_assoc]
    exact hg.div ((hg.const_mul b).const_add 1) (by positivity)
  exact ((hr.const_add 1).logb (b := 2) (by positivity)).const_mul τ

theorem mm_rate_sat {α : Type} {l : Filter α} {g : α → ℝ} {τ b : ℝ}
    (hb : 0 < b) (hg : Tendsto g l atTop) :
    Tendsto (fun i => mmRate τ b (g i)) l (𝓝 (τ * Real.logb 2 (1 + 1 / b))) := by
  have hd : Tendsto (fun i => 1 / g i + b) l (𝓝 b) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hg).add_const b
  have hr : Tendsto (fun i => g i / (1 + b * g i)) l (𝓝 (1 / b)) := by
    refine (tendsto_const_nhds.div hd hb.ne').congr' ?_
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with i hi
    rw [← div_div_div_cancel_right₀ hi.ne' (g i) (1 + b * g i), div_self hi.ne',
      add_div, mul_div_cancel_right₀ _ hi.ne']
    rfl
  exact ((hr.const_add 1).logb (b := 2) (by positivity)).const_mul τ

theorem mm_rate_div {α : Type} {l : Filter α} {g : α → ℝ} {τ : ℝ}
    (ht : 0 < τ) (hg : Tendsto g l atTop) :
    Tendsto (fun i => mmRate τ 0 (g i)) l atTop := by
  simp only [mmRate, zero_mul, add_zero, div_one]
  exact Tendsto.const_mul_atTop ht
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_atTop_add_const_left l 1 hg))

-- Choosing d = 1 / √x makes x*d vanish and d/(1+d) approach one.
private theorem mmp_small {x : ℝ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hp : ∀ᶠ p in atTop, 0 < x p)
    (bound : ∀ {x d : ℝ}, 0 < x → 0 < d →
      d / (1 + d) * Real.exp (-(x * d)) ≤ mmF x ∧ mmF x ≤ 1) :
    Tendsto (fun p => mmF (x p)) atTop (𝓝 1) := by
  have hs : Tendsto (fun p => Real.sqrt (x p)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hx.sqrt
  have hl : Tendsto (fun p => 1 / (Real.sqrt (x p) + 1) * Real.exp (-Real.sqrt (x p)))
      atTop (𝓝 1) := by
    simpa only [Pi.div_apply, zero_add, div_one, neg_zero, Real.exp_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div (hs.add_const 1) (by norm_num)).mul hs.neg.rexp
  refine hl.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [hp] with p h
    have hsq := Real.sqrt_pos.2 h
    have hlow := (bound h (one_div_pos.2 hsq)).1
    rw [← div_div_div_cancel_right₀ hsq.ne' 1 (Real.sqrt (x p) + 1),
      add_div, div_self hsq.ne']
    rw [← mul_div_assoc, mul_one, Real.div_sqrt] at hlow
    exact hlow
  · filter_upwards [hp] with p h
    exact (bound h zero_lt_one).2

theorem mm_power {n : ℕ} {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (bound : ∀ {x d : ℝ}, 0 < x → 0 < d →
      d / (1 + d) * Real.exp (-(x * d)) ≤ mmF x ∧ mmF x ≤ 1) :
    Tendsto (fun p => mmGain p a s r) atTop (𝓝 ((n : ℝ) / a)) := by
  have hc : (∑ _i : Fin n, 1 / a) = (n : ℝ) / a := by
    simp [div_eq_mul_inv]
  rw [← hc]
  unfold mmGain
  refine tendsto_finsetSum _ fun i _ => ?_
  rcases hs.eq_or_lt with h | h
  · simp only [mmTerm, ite_eq_right ha.ne', ite_eq_left h.symm]
    exact tendsto_const_nhds
  · simp only [mmTerm, ite_eq_right ha.ne', ite_eq_right h.ne']
    have hx : Tendsto (fun p => s / (p * a * r i)) atTop (𝓝 0) :=
      ((tendsto_id.atTop_mul_const ha).atTop_mul_const (hr i)).const_div_atTop s
    have hp : ∀ᶠ p : ℝ in atTop, 0 < s / (p * a * r i) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hpos
      exact div_pos h (mul_pos (mul_pos hpos ha) (hr i))
    simpa only [mul_one] using (mmp_small hx hp bound).const_mul (1 / a)

theorem mm_ideal {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    Tendsto (fun p => mmGain p 0 s r) atTop atTop := by
  have hsum : 0 < ∑ i, r i :=
    Finset.sum_pos (fun i _ => hr i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp only [mmGain, mmTerm, ite_true, ← Finset.sum_div, ← Finset.mul_sum]
  exact (tendsto_id.atTop_mul_const hsum).atTop_div_const hs

-- One lower bound covers both removable boundary cases as well as positive noise
-- with positive array distortion. The integral estimate uses d = 1/x.
private theorem mmg_term {p a s t : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (ht : 0 < t)
    (bound : ∀ {x d : ℝ}, 0 < x → 0 < d →
      d / (1 + d) * Real.exp (-(x * d)) ≤ mmF x ∧ mmF x ≤ 1) :
    Real.exp (-1) * (p * t / (s + p * a * t)) ≤ mmTerm p a s t := by
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  unfold mmTerm
  rcases ha.eq_or_lt with ha0 | ha'
  · subst a
    simp only [ite_true, mul_zero, zero_mul, add_zero]
    exact mul_le_of_le_one_left (by positivity) he
  rw [ite_eq_right ha'.ne']
  rcases hs.eq_or_lt with hs0 | hs'
  · subst s
    rw [ite_eq_left rfl, zero_add]
    apply (mul_le_of_le_one_left (by positivity) he).trans_eq
    field_simp
  rw [ite_eq_right hs'.ne']
  have hpt : 0 < p * a * t := by positivity
  have h := (bound (div_pos hs' hpt) (div_pos hpt hs')).1
  rw [div_mul_div_cancel₀ hpt.ne', div_self hs'.ne'] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / a))
  field_simp

theorem mm_growth {p a s : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hd : 0 < a ∨ 0 < s) {r : (n : ℕ) → Fin n → ℝ} (hr : MmProfile r)
    (bound : ∀ {x d : ℝ}, 0 < x → 0 < d →
      d / (1 + d) * Real.exp (-(x * d)) ≤ mmF x ∧ mmF x ≤ 1) :
    Tendsto (fun n => mmGain p a s (r n)) atTop atTop := by
  obtain ⟨hpos, ⟨M, hM, hmax⟩, c, hc, hsum⟩ := hr
  have hden (t : ℝ) (ht : 0 < t) : 0 < s + p * a * t := by
    rcases hd with ha' | hs' <;> positivity
  let K := Real.exp (-1) * p / (s + p * a * M)
  have hK : 0 < K := div_pos (by positivity) (hden M hM)
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop hK (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
  filter_upwards [hsum] with n hn
  refine (mul_le_mul_of_nonneg_left hn hK.le).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (mmg_term hp ha hs (hpos n i) bound)
  unfold K
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact div_le_div_of_nonneg_left (mul_pos hp (hpos n i)).le (hden _ (hpos n i))
    (add_le_add_right (mul_le_mul_of_nonneg_left (hmax n i) (mul_nonneg hp.le ha)) _)

theorem mm_both {τ a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hd : 0 < a ∨ 0 < s) (ht : 0 ≤ τ) : MmLimits τ a b s := by
  constructor
  · intro n hn r hr
    rcases ht.eq_or_lt with hz | ht'
    · subst τ
      simpa only [mmRate, zero_mul, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
    rw [ite_eq_right ht'.ne']
    rcases ha.eq_or_lt with hz | ha'
    · subst a
      have hg := mm_ideal hn (hd.resolve_left (lt_irrefl _)) hr
      rcases hb.eq_or_lt with hz | hb'
      · subst b
        rw [ite_eq_left (And.intro rfl rfl)]
        exact mm_rate_div ht' hg
      · rw [ite_eq_right (fun h => hb'.ne' h.2)]
        have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        have heq : (n:ℝ)/(0+b*n) = 1/b := by
          rw [zero_add]
          field_simp
        rw [heq]
        exact mm_rate_sat hb' hg
    · rw [ite_eq_right (fun h => ha'.ne' h.1)]
      exact mm_rate_fin ha' hb (mm_power ha' hs hr mm_int)
  · intro p hp r hr
    rcases ht.eq_or_lt with hz | ht'
    · subst τ
      simpa only [mmRate, zero_mul, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    rw [ite_eq_right ht'.ne']
    have hg := mm_growth hp ha hs hd hr mm_int
    rcases hb.eq_or_lt with hz | hb'
    · subst b
      rw [ite_eq_left rfl]
      exact mm_rate_div ht' hg
    · rw [ite_eq_right hb'.ne']
      exact mm_rate_sat hb' hg

theorem prove_claim_2 : claim_2 := by
  intro a b s τ ha hb hs hd ht
  exact mm_both ha hb hs hd ht

theorem prove_claim_3 : claim_3 := by
  intro b a s τ hb ha hs hd ht
  exact mm_both ha hb hs hd ht

end Audit.A11238
