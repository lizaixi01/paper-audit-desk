import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11411

open Filter

noncomputable def stPsi (c u : ℝ) : ℝ := u ^ 2 / (2 * (1 - c * u))

-- η^(1/4) and its reciprocal are evaluated on the positive real axis.
noncomputable def stKone (η : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt η) + (Real.sqrt (Real.sqrt η))⁻¹) / Real.sqrt 2

noncomputable def stKtwo (η : ℝ) : ℝ := (Real.sqrt η + 1) / 2

noncomputable def stCurve (c η v r : ℝ) : ℝ :=
  Real.sqrt ((stKone η)^2 * v * r + (stKtwo η)^2 * c^2 * r^2) + stKtwo η * c * r

noncomputable def stIndex (η m v : ℝ) : ℝ := Real.log (v / m) / Real.log η

noncomputable def stCost (l α : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log (h x) + Real.log (l / α)

noncomputable def stBoundary (c l α η m : ℝ) (h : ℝ → ℝ) (v : ℝ) : ℝ :=
  stCurve c η v (stCost l α h (stIndex η m v))

-- [REPAIR] L1164–1165 specify positive h. Reciprocals and log at k=0 require h(0)>0. Only nonnegative arguments are used.
def stSpending (h : ℝ → ℝ) : Prop :=
  MonotoneOn h (Set.Ici 0) ∧ (∀ x : ℝ, 0 ≤ x → 0 < h x) ∧
  Summable (fun k : ℕ => 1 / h k) ∧ (∑' k : ℕ, 1 / h k) ≤ 1

noncomputable def stTail (α : ℝ) (h : ℝ → ℝ) (K : ℕ) : ℝ :=
  ∑' j : ℕ, α / h (↑(K+j) : ℝ)

-- Deterministic estimates, proved below before they are used.
def stLineEstimate : Prop :=
  ∀ c η b r : ℝ, 0 ≤ c → 1 < η → 0 < b → 0 < r →
    ∃ u : ℝ, 0 < u ∧ c * u < 1 ∧
      ∀ v L : ℝ, b ≤ v → v ≤ b * η → r ≤ L →
        r + stPsi c u * v ≤ u * stCurve c η v L

def stIndexEstimate : Prop :=
  ∀ η m v : ℝ, 1 < η → 0 < m → m ≤ v →
    0 ≤ stIndex η m v ∧
    (m * η ^ ⌊stIndex η m v⌋₊ ≤ v ∧ v ≤ (m * η ^ ⌊stIndex η m v⌋₊) * η) ∧
    (∀ w : ℝ, m ≤ w → w ≤ v → ⌊stIndex η m w⌋₊ ≤ ⌊stIndex η m v⌋₊)

open MeasureTheory
open scoped ENNReal

-- L905–917. The variance process need only be adapted. The dominating
-- supermartingale may be different for every value of the tilt.
def stGamma {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ) (μ : Measure Ω)
    (S V : ℕ → Ω → ℝ) (c l : ℝ) : Prop :=
  StronglyAdapted F S ∧ StronglyAdapted F V ∧ S 0 =ᵐ[μ] 0 ∧ V 0 =ᵐ[μ] 0 ∧
  (∀ t, ∀ᵐ ω ∂μ, 0 ≤ V t ω) ∧
  ∀ u : ℝ, 0 ≤ u → c*u < 1 →
    ∃ L : ℕ → Ω → ℝ, Supermartingale L F μ ∧ (∫ ω, L 0 ω ∂μ) ≤ l ∧
      ∀ t, ∀ᵐ ω ∂μ, Real.exp (u*S t ω - stPsi c u * V t ω) ≤ L t ω

def stLineProb : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S V : ℕ → Ω → ℝ) (c l u r : ℝ),
    stGamma F μ S V c l → 1 ≤ l → 0 < u → c*u < 1 → 0 < r →
    μ {ω | ∃ t : ℕ, 1 ≤ t ∧ r + stPsi c u * V t ω ≤ u * S t ω} ≤
      ENNReal.ofReal (l / Real.exp r)

-- L987–992, L1195–1208. A bound for every member of the class is the
-- uniform supremum bound. Natural time starts at 1 for both events.
-- [REPAIR] L915–916 use a.s. comparisons. Initial and nonnegativity conditions also allow null-set exceptions.
def claim_1 : Prop :=
  ∀ (c l α η m : ℝ) (h : ℝ → ℝ), 0 ≤ c → 1 ≤ l → 0 < α → α < 1 →
    1 < η → 0 < m → stSpending h →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ) (μ : Measure Ω)
      [IsProbabilityMeasure μ] (S V : ℕ → Ω → ℝ), stGamma F μ S V c l →
      μ {ω | ∃ t : ℕ, 1 ≤ t ∧ stBoundary c l α η m h (max (V t ω) m) ≤ S t ω}
        ≤ ENNReal.ofReal α ∧
      ∀ v₀ : ℝ, m ≤ v₀ →
        μ {ω | ∃ t : ℕ, 1 ≤ t ∧ v₀ ≤ V t ω ∧ stBoundary c l α η m h (V t ω) ≤ S t ω}
          ≤ ENNReal.ofReal (stTail α h ⌊stIndex η m v₀⌋₊)

-- The positive inverse at r/y, written without division by c.
private lemma stLaTilt {c r y : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hy : 0 < y) :
    ∃ u : ℝ, 0 < u ∧ c * u < 1 ∧ stPsi c u = r / y ∧
      u * (c * r + Real.sqrt ((c * r)^2 + 2 * r * y)) = 2 * r := by
  let z := Real.sqrt ((c * r)^2 + 2 * r * y)
  have hprod := mul_pos (mul_pos zero_lt_two hr) hy
  have hz : z^2 = (c * r)^2 + 2 * r * y :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) hprod.le)
  have hlt : c * r < z :=
    Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ hprod)
  let d := c * r + z
  have hcr := mul_nonneg hc hr.le
  have hd : 0 < d := add_pos_of_nonneg_of_pos hcr (hcr.trans_lt hlt)
  let u := 2 * r / d
  have hud : u * d = 2 * r := div_mul_cancel₀ _ hd.ne'
  have hcu : c * u < 1 := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [mul_assoc, hud, one_mul]
    calc
      c * (2 * r) = c * r + c * r := by ring
      _ < d := add_lt_add_of_le_of_lt le_rfl hlt
  refine ⟨u, div_pos (mul_pos zero_lt_two hr) hd, hcu, ?_, hud⟩
  have hkey : (1 - c * u) * d^2 = 2 * r * y := by
    calc
      (1 - c * u) * d^2 = (d - c * (u * d)) * d := by ring
      _ = z^2 - (c * r)^2 := by rw [hud]; unfold d; ring
      _ = 2 * r * y := by rw [hz, add_sub_cancel_left]
  unfold stPsi
  apply (div_eq_div_iff (mul_pos zero_lt_two (sub_pos.mpr hcu)).ne' hy.ne').mpr
  apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
  calc
    u^2 * y * d^2 = (u * d)^2 * y := by ring
    _ = r * 2 * (2 * r * y) := by rw [hud]; ring
    _ = r * (2 * (1 - c * u)) * d^2 := by rw [← hkey]; ring

private lemma stLaKone {η : ℝ} (hw : 0 < Real.sqrt η) :
    (stKone η)^2 * (2 * Real.sqrt η) = (Real.sqrt η + 1)^2 := by
  let t := Real.sqrt (Real.sqrt η)
  have ht : 0 < t := Real.sqrt_pos.mpr hw
  have hsq : t^2 = Real.sqrt η := Real.sq_sqrt hw.le
  have hp : (t + t⁻¹) * t = Real.sqrt η + 1 := by
    rw [add_mul, inv_mul_cancel₀ ht.ne', ← sq, hsq]
  unfold stKone
  rw [div_pow, Real.sq_sqrt zero_lt_two.le]
  calc
    (t + t⁻¹)^2 / 2 * (2 * Real.sqrt η) = (t + t⁻¹)^2 * Real.sqrt η := by ring
    _ = ((t + t⁻¹) * t)^2 := by rw [mul_pow, hsq]
    _ = (Real.sqrt η + 1)^2 := by rw [hp]

-- For the geometric midpoint y, the squared estimate has slack (v-b)(bη-v)
-- after multiplying through by 2y. Both endpoints are included.
private lemma stLaEpoch {η b v y a : ℝ} (hη : 0 < η) (hb : 0 < b)
    (hbv : b ≤ v) (hvb : v ≤ b * η) (hy : y = b * Real.sqrt η)
    (ha : a * (2 * y) = y + v) :
    a ≤ stKtwo η ∧ a^2 * (2 * y) ≤ (stKone η)^2 * v := by
  let w := Real.sqrt η
  have hw : 0 < w := Real.sqrt_pos.mpr hη
  have hsq : w^2 = η := Real.sq_sqrt hη.le
  have hpos : 0 < 2 * y := by rw [hy]; exact mul_pos zero_lt_two (mul_pos hb hw)
  have hvw : v ≤ b * w^2 := by rw [hsq]; exact hvb
  constructor
  · apply (mul_le_mul_iff_left₀ hpos).mp
    rw [ha, hy]
    calc
      b * w + v ≤ b * w + b * w^2 := add_le_add le_rfl hvw
      _ = stKtwo η * (2 * (b * w)) := by unfold stKtwo w; ring
  · apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      a^2 * (2 * y) * (2 * y) = (a * (2 * y))^2 := by ring
      _ = (b * w + v)^2 := by rw [ha, hy]
      _ ≤ (w + 1)^2 * b * v := by
        apply sub_nonneg.mp
        rw [show (w + 1)^2 * b * v - (b * w + v)^2 = (v - b) * (b * w^2 - v) by ring]
        exact mul_nonneg (sub_nonneg.mpr hbv) (sub_nonneg.mpr hvw)
      _ = (stKone η)^2 * v * (2 * y) := by
        unfold w
        rw [← stLaKone hw, hy]
        ring

private lemma stLaCurve {c η v r L y a : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hr : 0 < r) (hL : r ≤ L) (hy : 0 < y) (ha : 0 ≤ a)
    (ha₂ : a ≤ stKtwo η) (ha₁ : a^2 * (2 * y) ≤ (stKone η)^2 * v) :
    a * (c * r + Real.sqrt ((c * r)^2 + 2 * r * y)) ≤ stCurve c η v L := by
  have hlin : a * c * r ≤ stKtwo η * c * L :=
    mul_le_mul (mul_le_mul_of_nonneg_right ha₂ hc) hL hr.le (mul_nonneg (ha.trans ha₂) hc)
  have hlin₂ := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ha hc) hr.le) hlin 2
  have hrad := add_nonneg (sq_nonneg (c * r)) (mul_pos (mul_pos zero_lt_two hr) hy).le
  unfold stCurve
  rw [mul_add, add_comm (a * (c * r)), ← mul_assoc a c r]
  refine add_le_add (Real.le_sqrt_of_sq_le ?_) hlin
  calc
    (a * Real.sqrt ((c * r)^2 + 2 * r * y))^2 =
        a^2 * (2 * y) * r + (a * c * r)^2 := by rw [mul_pow, Real.sq_sqrt hrad]; ring
    _ ≤ (stKone η)^2 * v * L + (stKtwo η * c * L)^2 :=
      add_le_add (mul_le_mul ha₁ hL hr.le (mul_nonneg (sq_nonneg _) hv)) hlin₂
    _ = (stKone η)^2 * v * L + (stKtwo η)^2 * c^2 * L^2 := by ring

theorem st_line : stLineEstimate := by
  intro c η b r hc hη hb hr
  have hη₀ := zero_lt_one.trans hη
  let y := b * Real.sqrt η
  have hy : 0 < y := mul_pos hb (Real.sqrt_pos.mpr hη₀)
  obtain ⟨u, hu, hcu, hψ, hud⟩ := stLaTilt hc hr hy
  refine ⟨u, hu, hcu, ?_⟩
  intro v L hbv hvb hL
  let a := (y + v) / (2 * y)
  have hv := hb.trans_le hbv
  have hden := mul_pos zero_lt_two hy
  have ha : a * (2 * y) = y + v := div_mul_cancel₀ _ hden.ne'
  have ha₀ : 0 < a := div_pos (add_pos hy hv) hden
  obtain ⟨ha₂, ha₁⟩ := stLaEpoch hη₀ hb hbv hvb rfl ha
  let d := c * r + Real.sqrt ((c * r)^2 + 2 * r * y)
  calc
    r + stPsi c u * v = (r / y) * (y + v) := by
      rw [hψ, mul_add, div_mul_cancel₀ _ hy.ne']
    _ = (r / y) * (a * (2 * y)) := by rw [ha]
    _ = ((r / y) * y) * 2 * a := by ring
    _ = (u * d) * a := by unfold d; rw [div_mul_cancel₀ _ hy.ne', hud]; ring
    _ = u * (a * d) := by ring
    _ ≤ u * stCurve c η v L :=
      mul_le_mul_of_nonneg_left (stLaCurve hc hv.le hr hL hy ha₀.le ha₂ ha₁) hu.le

theorem st_index : stIndexEstimate := by
  intro η m v hη hm hmv
  have hηpos : 0 < η := lt_trans zero_lt_one hη
  have hlog : 0 < Real.log η := Real.log_pos hη
  have hv : 0 < v := lt_of_lt_of_le hm hmv
  have hratio : 1 ≤ v / m := (one_le_div hm).2 hmv
  have hindex : 0 ≤ stIndex η m v := div_nonneg (Real.log_nonneg hratio) hlog.le
  let k := ⌊stIndex η m v⌋₊
  have hlower : (k : ℝ) ≤ Real.log (v / m) / Real.log η := Nat.floor_le hindex
  have hupper : Real.log (v / m) / Real.log η < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one (stIndex η m v)
  have hlowpow : η ^ k ≤ v / m := by
    apply (Real.log_le_log_iff (pow_pos hηpos k) (div_pos hv hm)).mp
    simpa only [Real.log_pow] using (le_div_iff₀ hlog).mp hlower
  have hhighpow : v / m ≤ η ^ (k + 1) := by
    apply (Real.log_le_log_iff (div_pos hv hm) (pow_pos hηpos (k + 1))).mp
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using ((div_lt_iff₀ hlog).mp hupper).le
  refine ⟨hindex, ⟨?_, ?_⟩, ?_⟩
  · simpa only [mul_comm m] using (le_div_iff₀ hm).mp hlowpow
  · simpa only [pow_succ, mul_comm _ m, ← mul_assoc] using (div_le_iff₀ hm).mp hhighpow
  · intro w hmw hwv
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hlog.le
    exact Real.log_le_log (div_pos (lt_of_lt_of_le hm hmw) hm)
      (div_le_div_of_nonneg_right hwv hm.le)

-- Stop on the closed half-line, with the horizon as the default time.
-- The value at the horizon is nonnegative a.e. even when there is no hit.
theorem stViFinite {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℕ → Ω → ℝ}
    (hL : Supermartingale L F μ) (hpos : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ L t ω)
    {l a : ℝ} (hinit : (∫ ω, L 0 ω ∂μ) ≤ l) (ha : 0 < a) (n : ℕ) :
    μ {ω | ∃ t ∈ Set.Icc 1 n, L t ω ∈ Set.Ici a} ≤ ENNReal.ofReal (l / a) := by
  let τ : Ω → WithTop ℕ := fun ω => ↑(hittingBtwn L (Set.Ici a) 1 n ω)
  have ht : IsStoppingTime F τ :=
    hL.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb : ∀ ω, τ ω ≤ ↑n := fun ω => WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hstop := hL.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) ht
    (fun _ => WithTop.coe_le_coe.mpr (Nat.zero_le _)) hb
  change (∫ ω, -L 0 ω ∂μ) ≤ ∫ ω, -stoppedValue L τ ω ∂μ at hstop
  rw [integral_neg, integral_neg, neg_le_neg_iff] at hstop
  have hp : 0 ≤ᵐ[μ] stoppedValue L τ :=
    hpos.mono fun ω h => h (τ ω).untopA
  have hm := mul_meas_ge_le_integral_of_nonneg hp
    (integrable_stoppedValue ℕ ht hL.integrable hb) a
  calc
    _ ≤ μ {ω | a ≤ stoppedValue L τ ω} :=
      measure_mono fun _ h => stoppedValue_hittingBtwn_mem h
    _ ≤ _ := by
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' ha).mpr (hm.trans (hstop.trans hinit)))

-- L2432–2441. Countable time gives a single full-measure set of domination.
theorem st_ville : stLineProb := by
  intro Ω mΩ F μ _ S V c l u r hΓ _ hu hcu _
  obtain ⟨_, _, _, _, _, hΓ⟩ := hΓ
  obtain ⟨L, hL, hinit, hdom⟩ := hΓ u hu.le hcu
  have hall : ∀ᵐ ω ∂μ, ∀ t, Real.exp (u * S t ω - stPsi c u * V t ω) ≤ L t ω :=
    ae_all_iff.mpr hdom
  have hp : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ L t ω :=
    hall.mono fun _ h t => (Real.exp_pos _).le.trans (h t)
  let A : ℕ → Set Ω := fun n => {ω | ∃ t ∈ Set.Icc 1 n, L t ω ∈ Set.Ici (Real.exp r)}
  have hA : Monotone A := by
    intro n m hnm ω h
    obtain ⟨t, ht, hLω⟩ := h
    exact ⟨t, ⟨ht.1, ht.2.trans hnm⟩, hLω⟩
  refine le_trans (b := μ (⋃ n, A n)) (measure_mono_ae ?_) ?_
  · filter_upwards [hall] with ω h
    rintro ⟨t, ht, hcross⟩
    exact Set.mem_iUnion.mpr ⟨t, t, ⟨ht, le_rfl⟩,
      (Real.exp_le_exp.mpr (le_sub_iff_add_le.mpr hcross)).trans (h t)⟩
  · rw [hA.measure_iUnion]
    exact iSup_le (stViFinite hL hp hinit (Real.exp_pos r))

open MeasureTheory
open scoped ENNReal

lemma st_budget {h : ℝ → ℝ} (H : stSpending h) {l α : ℝ}
    (hl : 1 ≤ l) (ha : 0 < α) (ha' : α < 1) (k : ℕ) :
    0 < stCost l α h k ∧ l / Real.exp (stCost l α h k) = α / h k := by
  have hp (i : ℕ) : 0 < h i := H.2.1 _ (Nat.cast_nonneg i)
  have hu : 1 ≤ h k := by
    have hsum : 1 / h k ≤ 1 :=
      (H.2.2.1.le_tsum k (fun i _ => div_nonneg zero_le_one (hp i).le)).trans H.2.2.2
    simpa using (div_le_iff₀ (hp k)).mp hsum
  have hla : 1 < l / α := (one_lt_div ha).mpr (ha'.trans_le hl)
  unfold stCost
  refine ⟨add_pos_of_nonneg_of_pos (Real.log_nonneg hu) (Real.log_pos hla), ?_⟩
  rw [Real.exp_add, Real.exp_log (hp k), Real.exp_log (zero_lt_one.trans hla)]
  have hl0 := zero_lt_one.trans_le hl
  have hk := hp k
  field_simp

lemma st_tail_summable {h : ℝ → ℝ} (H : stSpending h) (α : ℝ) (K : ℕ) :
    Summable (fun j : ℕ => α / h (↑(K+j) : ℝ)) := by
  have ht := H.2.2.1.mul_left α
  have hs := (summable_nat_add_iff K).2 ht
  simpa only [mul_one_div, Nat.add_comm K] using hs

lemma st_tail_zero {h : ℝ → ℝ} (H : stSpending h) {α : ℝ} (ha : 0 < α) :
    stTail α h 0 ≤ α := by
  have he : stTail α h 0 = α * ∑' k : ℕ, 1 / h k := by
    rw [← H.2.2.1.tsum_mul_left α]
    simp only [stTail, Nat.zero_add, mul_one_div]
  rw [he]
  exact mul_le_of_le_one_right ha.le H.2.2.2

-- The same deterministic partition controls both events. Smoothing v to
-- max(v,m) before applying the line also handles zero variance.
lemma st_epochs (hline : stLineEstimate) (hindex : stIndexEstimate)
    {c l α η m : ℝ} {h : ℝ → ℝ} (hc : 0 ≤ c) (hl : 1 ≤ l) (ha : 0 < α)
    (ha' : α < 1) (heta : 1 < η) (hm : 0 < m) (H : stSpending h) :
    ∃ u : ℕ → ℝ, (∀ k, 0 < u k ∧ c * u k < 1) ∧
      ∀ x : ℝ, let v := max x m
               let k := ⌊stIndex η m v⌋₊
               stCost l α h k + stPsi c (u k) * x ≤ u k * stBoundary c l α η m h v := by
  have hη := zero_lt_one.trans heta
  choose u hu hc' hh using fun k : ℕ =>
    hline c η (m*η^k) (stCost l α h k) hc heta (by positivity) (st_budget H hl ha ha' k).1
  refine ⟨u,fun k => ⟨hu k,hc' k⟩,?_⟩
  intro x
  let v := max x m
  let k := ⌊stIndex η m v⌋₊
  obtain ⟨hi, ⟨hb, ht⟩, _⟩ := hindex η m v heta hm (le_max_right _ _)
  have he := H.1 (Set.mem_Ici.mpr (Nat.cast_nonneg (α := ℝ) k))
    (Set.mem_Ici.mpr hi) (Nat.floor_le hi)
  have hL : stCost l α h k ≤ stCost l α h (stIndex η m v) :=
    add_le_add_left (Real.log_le_log (H.2.1 _ (Nat.cast_nonneg k)) he) _
  have hn : 0 ≤ stPsi c (u k) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hc' k).le))
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left x m) hn) _)
    (hh k v _ hb ht hL)

theorem st_all (hline : stLineEstimate) (hindex : stIndexEstimate) (hprob : stLineProb) :
    claim_1 := by
  intro c l α η m h hc hl ha ha' heta hm H Ω mΩ F μ prob S V G
  obtain ⟨u,hu,hstep⟩ := st_epochs hline hindex hc hl ha ha' heta hm H
  let E : ℕ → Set Ω := fun k =>
    {ω | ∃ t : ℕ, 1 ≤ t ∧ stCost l α h k + stPsi c (u k) * V t ω ≤ u k * S t ω}
  have hE (k : ℕ) : μ (E k) ≤ ENNReal.ofReal (α / h k) := by
    obtain ⟨hr,he⟩ := st_budget H hl ha ha' k
    rw [← he]
    exact hprob F μ S V c l (u k) _ G hl (hu k).1 (hu k).2 hr
  have ht (K : ℕ) : μ (⋃ j : ℕ, E (K+j)) ≤ ENNReal.ofReal (stTail α h K) := by
    unfold stTail
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => div_nonneg ha.le (H.2.1 _ (Nat.cast_nonneg _)).le)
      (st_tail_summable H α K)]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun j => hE (K+j))
  have hcros (t : ℕ) (ω : Ω) (ht1 : 1 ≤ t)
      (hs : stBoundary c l α η m h (max (V t ω) m) ≤ S t ω) :
      ω ∈ E ⌊stIndex η m (max (V t ω) m)⌋₊ := by
    exact ⟨t,ht1,(hstep (V t ω)).trans (mul_le_mul_of_nonneg_left hs (hu _).1.le)⟩
  constructor
  · refine le_trans (measure_mono ?_) ((ht 0).trans (ENNReal.ofReal_le_ofReal (st_tail_zero H ha)))
    rintro ω ⟨t,ht1,hs⟩
    exact Set.mem_iUnion.mpr ⟨_,by simpa only [zero_add] using hcros t ω ht1 hs⟩
  · intro v₀ hv₀
    refine le_trans (measure_mono ?_) (ht _)
    rintro ω ⟨t,ht1,hv,hs⟩
    have hv' := hv₀.trans hv
    have hle := (hindex η m (V t ω) heta hm hv').2.2 v₀ hv₀ hv
    have hcross := hcros t ω ht1 (by rw [max_eq_left hv']; exact hs)
    rw [max_eq_left hv'] at hcross
    exact Set.mem_iUnion.mpr ⟨_,by rw [Nat.add_sub_of_le hle]; exact hcross⟩

theorem prove_claim_1 : claim_1 := st_all st_line st_index st_ville

open MeasureTheory
open scoped ENNReal

noncomputable def stNormal (l α ρ v : ℝ) : ℝ :=
  Real.sqrt ((v + ρ) * Real.log (l^2 * (v + ρ) / (α^2 * ρ)))

-- L2644–2654. At scale zero the sub-gamma exponent is u²/2
-- on the entire nonnegative half-line, exactly the sub-Gaussian case.
-- [REPAIR] Initial values and nonnegativity may hold a.s. (L905–916). L1342–1359 ask joint measurability to mix L. For L2644–2654 we mix only the stopped exponential and need no jointly measurable choice of L.
def claim_2 : Prop :=
  ∀ (l α ρ : ℝ), 1 ≤ l → 0 < α → α < 1 → 0 < ρ →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ) (μ : Measure Ω)
      [IsProbabilityMeasure μ] (S V : ℕ → Ω → ℝ),
      stGamma F μ S V 0 l → stGamma F μ (fun t ω => -S t ω) V 0 l →
      ENNReal.ofReal (1-α) ≤ μ {ω | ∀ t : ℕ, 1 ≤ t → |S t ω| < stNormal l α ρ (V t ω)}

noncomputable def stWeight (ρ z : ℝ) : ℝ :=
  Real.sqrt (ρ / (2 * Real.pi)) * Real.exp (-(ρ / 2) * z^2)

noncomputable def stExp (s v z : ℝ) : ℝ := Real.exp (z*s - z^2/2*v)

noncomputable def stMix (ρ s v : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ, ENNReal.ofReal (stWeight ρ z) * ENNReal.ofReal (stExp s v z)

def stIntegralLaw : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    (∫⁻ z : ℝ, ENNReal.ofReal (stWeight ρ z)) = 1 ∧
    ∀ s v : ℝ, 0 ≤ v →
      stMix ρ s v =
        ENNReal.ofReal (Real.sqrt (ρ / (v+ρ)) * Real.exp (s^2 / (2*(v+ρ))))

def stStoppedLaw : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S V : ℕ → Ω → ℝ) (l : ℝ),
    stGamma F μ S V 0 l → stGamma F μ (fun t ω => -S t ω) V 0 l →
    ∀ (T : Ω → WithTop ℕ), IsStoppingTime F T → ∀ n : ℕ, (∀ ω, T ω ≤ ↑n) →
      Measurable (stoppedValue S T) ∧ Measurable (stoppedValue V T) ∧
      (∀ᵐ ω ∂μ, 0 ≤ stoppedValue V T ω) ∧
      (∀ z : ℝ, (∫⁻ ω, ENNReal.ofReal (stExp (stoppedValue S T ω)
        (stoppedValue V T ω) z) ∂μ) ≤ ENNReal.ofReal l)

theorem st_threshold (l α ρ s v : ℝ) (hl : 1 ≤ l) (ha : 0 < α) (ha' : α < 1)
    (hr : 0 < ρ) (hv : 0 ≤ v) (hs : stNormal l α ρ v ≤ |s|) :
    l / α ≤ Real.sqrt (ρ / (v+ρ)) * Real.exp (s^2 / (2*(v+ρ))) := by
  have hlpos := lt_of_lt_of_le zero_lt_one hl
  have hsum := add_pos_of_nonneg_of_pos hv hr
  let R := l ^ 2 * (v + ρ) / (α ^ 2 * ρ)
  have hαl : α ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ ha.le (ha'.le.trans hl) 2
  have hR : 1 ≤ R := by
    apply (one_le_div (mul_pos (sq_pos_of_pos ha) hr)).2
    exact mul_le_mul hαl (le_add_of_nonneg_left hv) hr.le (sq_nonneg l)
  have hsquare : (v + ρ) * Real.log R ≤ s ^ 2 := by
    change Real.sqrt ((v + ρ) * Real.log R) ≤ |s| at hs
    simpa only [Real.sq_sqrt (mul_nonneg hsum.le (Real.log_nonneg hR)), sq_abs] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have hexpo : Real.log R / 2 ≤ s^2 / (2*(v+ρ)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hsum)).2
    linarith only [hsquare]
  have hlogR : Real.log R = 2 * Real.log l + Real.log (v + ρ) -
      (2 * Real.log α + Real.log ρ) := by
    dsimp only [R]
    rw [Real.log_div (mul_pos (sq_pos_of_pos hlpos) hsum).ne'
      (mul_pos (sq_pos_of_pos ha) hr).ne',
      Real.log_mul (sq_pos_of_pos hlpos).ne' hsum.ne',
      Real.log_mul (sq_pos_of_pos ha).ne' hr.ne', Real.log_pow, Real.log_pow]
    norm_num
  apply (Real.log_le_log_iff (div_pos hlpos ha)
    (mul_pos (Real.sqrt_pos.2 (div_pos hr hsum)) (Real.exp_pos _))).mp
  rw [Real.log_div hlpos.ne' ha.ne',
    Real.log_mul (Real.sqrt_pos.2 (div_pos hr hsum)).ne' (Real.exp_pos _).ne',
    Real.log_sqrt (div_nonneg hr.le hsum.le), Real.log_div hr.ne' hsum.ne', Real.log_exp]
  linarith only [hexpo, hlogR]

-- Fix the tilt before choosing the dominating supermartingale. We only
-- integrate its stopped value over Ω, never over the space of tilts.
theorem stStopNonneg {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S V : ℕ → Ω → ℝ} {l : ℝ}
    (hΓ : stGamma F μ S V 0 l) {T : Ω → WithTop ℕ} (ht : IsStoppingTime F T)
    {n : ℕ} (hb : ∀ ω, T ω ≤ ↑n) {z : ℝ} (hz : 0 ≤ z) :
    (∫⁻ ω, ENNReal.ofReal (stExp (stoppedValue S T ω) (stoppedValue V T ω) z) ∂μ) ≤
      ENNReal.ofReal l := by
  obtain ⟨_, _, _, _, _, hΓ⟩ := hΓ
  obtain ⟨L, hL, hinit, hdom⟩ := hΓ z hz (by simp)
  have hpsi : stPsi 0 z = z^2 / 2 := by simp [stPsi]
  simp only [hpsi] at hdom
  have hall : ∀ᵐ ω ∂μ, ∀ t, stExp (S t ω) (V t ω) z ≤ L t ω :=
    ae_all_iff.mpr hdom
  have hd : ∀ᵐ ω ∂μ, stExp (stoppedValue S T ω) (stoppedValue V T ω) z ≤
      stoppedValue L T ω := hall.mono fun ω h => h (T ω).untopA
  have hp : 0 ≤ᵐ[μ] stoppedValue L T :=
    hd.mono fun _ h => (Real.exp_pos _).le.trans h
  have hstop := hL.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) ht
    (fun _ => bot_le) hb
  change (∫ ω, -L 0 ω ∂μ) ≤ ∫ ω, -stoppedValue L T ω ∂μ at hstop
  rw [integral_neg, integral_neg, neg_le_neg_iff] at hstop
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (stoppedValue L T ω) ∂μ :=
      lintegral_mono_ae (hd.mono fun _ h => ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal (∫ ω, stoppedValue L T ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_stoppedValue ℕ ht hL.integrable hb) hp).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hstop.trans hinit)

-- L2644–2654. The second sub-Gaussian assumption supplies the negative tilts.
theorem st_stopped : stStoppedLaw := by
  intro Ω mΩ F μ _ S V l hΓ hneg T ht n hb
  have hS := hΓ.1
  have hV := hΓ.2.1
  have hpos := hΓ.2.2.2.2.1
  refine ⟨(measurable_stoppedValue hS.isStronglyProgressive_of_discrete ht).mono
    ht.measurableSpace_le le_rfl,
    (measurable_stoppedValue hV.isStronglyProgressive_of_discrete ht).mono
      ht.measurableSpace_le le_rfl, ?_, ?_⟩
  · have hall : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ V t ω := ae_all_iff.mpr hpos
    exact hall.mono fun ω h => h (T ω).untopA
  · intro z
    rcases le_total 0 z with hz | hz
    · exact stStopNonneg hΓ ht hb hz
    · simpa only [stoppedValue, stExp, neg_mul_neg, neg_sq] using
        stStopNonneg hneg ht hb (neg_nonneg.mpr hz)

open MeasureTheory
open scoped ENNReal

lemma stGsShift (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    (∫⁻ z : ℝ, ENNReal.ofReal (a * Real.exp (-b * (z - c)^2))) =
      ENNReal.ofReal (a * Real.sqrt (Real.pi / b)) := by
  have hi : Integrable (fun z : ℝ => a * Real.exp (-b * (z - c)^2)) :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right c).const_mul a
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => mul_nonneg ha (Real.exp_pos _).le), integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun x : ℝ => Real.exp (-b * x^2)) c,
    integral_gaussian]

lemma stGsScale (ρ t : ℝ) (hρ : 0 < ρ) (ht : 0 < t) :
    Real.sqrt (ρ / (2 * Real.pi)) * Real.sqrt (Real.pi / (t / 2)) =
      Real.sqrt (ρ / t) := by
  have hp := Real.pi_pos
  rw [← Real.sqrt_mul (by positivity : 0 ≤ ρ / (2 * Real.pi))]
  congr 1
  field_simp

lemma stGsMix (ρ s v : ℝ) (hρ : 0 < ρ) (hv : 0 ≤ v) :
    stMix ρ s v =
      ENNReal.ofReal (Real.sqrt (ρ / (v+ρ)) * Real.exp (s^2 / (2*(v+ρ)))) := by
  have ht : 0 < v + ρ := add_pos_of_nonneg_of_pos hv hρ
  have hs (z : ℝ) :
      -(ρ / 2) * z^2 + (z*s - z^2/2*v) =
        s^2 / (2*(v+ρ)) + -((v+ρ)/2) * (z - s/(v+ρ))^2 := by
    field_simp
    ring
  calc
    stMix ρ s v = ∫⁻ z : ℝ, ENNReal.ofReal
        (Real.sqrt (ρ / (2 * Real.pi)) * Real.exp (s^2 / (2*(v+ρ))) *
          Real.exp (-((v+ρ)/2) * (z - s/(v+ρ))^2)) := by
      unfold stMix
      apply lintegral_congr
      intro z
      have hw : 0 ≤ stWeight ρ z := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul hw, stWeight, stExp, mul_assoc, ← Real.exp_add,
        hs, Real.exp_add, mul_assoc]
    _ = _ := by
      rw [stGsShift]
      · rw [mul_right_comm, stGsScale ρ (v+ρ) hρ ht]
      · positivity
      · positivity

theorem st_integral : stIntegralLaw := by
  intro ρ hρ
  refine ⟨?_, fun s v hv => stGsMix ρ s v hρ hv⟩
  simpa [stMix, stExp, div_self hρ.ne'] using stGsMix ρ 0 0 hρ le_rfl

open MeasureTheory
open scoped ENNReal

-- Integrate the exponential after stopping. No choice of the family of
-- supermartingales has to be measurable in the tilt parameter.
lemma st_mix_control {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    {l ρ : ℝ} (hn : (∫⁻ z : ℝ, ENNReal.ofReal (stWeight ρ z)) = 1)
    (he : ∀ z : ℝ, (∫⁻ ω, ENNReal.ofReal (stExp (X ω) (Y ω) z) ∂μ) ≤ ENNReal.ofReal l)
    (r : ℝ) :
    ENNReal.ofReal r * μ {ω | ENNReal.ofReal r ≤ stMix ρ (X ω) (Y ω)} ≤ ENNReal.ofReal l := by
  let f : Ω → ℝ → ℝ≥0∞ := fun ω z =>
    ENNReal.ofReal (stWeight ρ z) * ENNReal.ofReal (stExp (X ω) (Y ω) z)
  have hf : Measurable (Function.uncurry f) := by
    simp only [f,stWeight,stExp]
    fun_prop
  have hm : Measurable (fun ω => stMix ρ (X ω) (Y ω)) :=
    Measurable.lintegral_prod_right (ν := volume) (f := f) hf
  refine (mul_meas_ge_le_lintegral hm _).trans ?_
  change (∫⁻ ω, ∫⁻ z : ℝ, f ω z ∂volume ∂μ) ≤ _
  rw [lintegral_lintegral_swap (f := f) hf.aemeasurable]
  calc
    _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (stWeight ρ z) * ENNReal.ofReal l := by
      refine lintegral_mono fun z => ?_
      dsimp only [f]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (he z) _
    _ = ENNReal.ofReal l := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hn, one_mul]

def stThresholdLaw : Prop :=
  ∀ l α ρ s v : ℝ, 1 ≤ l → 0 < α → α < 1 → 0 < ρ → 0 ≤ v →
    stNormal l α ρ v ≤ |s| →
    l / α ≤ Real.sqrt (ρ / (v+ρ)) * Real.exp (s^2 / (2*(v+ρ)))

lemma st_normal_finite (hG : stIntegralLaw) (hStop : stStoppedLaw)
    (hBound : stThresholdLaw) {l α ρ : ℝ} (hl : 1 ≤ l)
    (ha : 0 < α) (ha' : α < 1) (hr : 0 < ρ)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S V : ℕ → Ω → ℝ}
    (hp : stGamma F μ S V 0 l) (hm : stGamma F μ (fun t ω => -S t ω) V 0 l) (n : ℕ) :
    μ {ω | ∃ t ∈ Set.Icc 1 n, stNormal l α ρ (V t ω) ≤ |S t ω|} ≤ ENNReal.ofReal α := by
  let Z := fun t ω => |S t ω| - stNormal l α ρ (V t ω)
  have had : Adapted F Z := by
    intro t
    have hS := hp.1.adapted t
    have hV := hp.2.1.adapted t
    let _ : MeasurableSpace Ω := F t
    have hs : Measurable (stNormal l α ρ) := by unfold stNormal; fun_prop
    exact hS.norm.sub (hs.comp hV)
  let T : Ω → WithTop ℕ := fun ω => ↑(hittingBtwn Z (Set.Ici 0) 1 n ω)
  have hs : IsStoppingTime F T := had.isStoppingTime_hittingBtwn measurableSet_Ici
  have hT : ∀ ω, T ω ≤ ↑n := fun ω => WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  obtain ⟨hX,hY,hpos,hex⟩ := hStop F μ S V l hp hm T hs n hT
  obtain ⟨hw,hform⟩ := hG ρ hr
  have hmarkov := st_mix_control μ _ _ hX hY hw hex (l / α)
  have hla := div_pos (zero_lt_one.trans_le hl) ha
  have hbase : ENNReal.ofReal (l/α) * ENNReal.ofReal α = ENNReal.ofReal l := by
    rw [← ENNReal.ofReal_mul hla.le, div_mul_cancel₀ _ ha.ne']
  refine le_trans (measure_mono_ae ?_) ((ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr hla).ne' ENNReal.ofReal_ne_top).mp (hmarkov.trans_eq hbase.symm))
  filter_upwards [hpos] with ω hω
  rintro ⟨t,ht,h⟩
  have hz : stoppedValue Z T ω ∈ Set.Ici (0 : ℝ) :=
    stoppedValue_hittingBtwn_mem (s := Set.Ici (0 : ℝ)) (u := Z)
      ⟨t,ht, Set.mem_Ici.mpr (sub_nonneg.mpr h)⟩
  have hgap : stNormal l α ρ (stoppedValue V T ω) ≤ |stoppedValue S T ω| :=
    sub_nonneg.mp (Set.mem_Ici.mp hz)
  change ENNReal.ofReal (l / α) ≤ stMix ρ (stoppedValue S T ω) (stoppedValue V T ω)
  rw [hform _ _ hω]
  exact ENNReal.ofReal_le_ofReal (hBound _ _ _ _ _ hl ha ha' hr hω hgap)

theorem st_normal_all (hG : stIntegralLaw) (hStop : stStoppedLaw) (hBound : stThresholdLaw) :
    claim_2 := by
  intro l α ρ hl ha ha' hr Ω mΩ F μ prob S V hp hm
  let A : ℕ → Set Ω := fun n => {ω | ∃ t ∈ Set.Icc 1 n, stNormal l α ρ (V t ω) ≤ |S t ω|}
  have hA : Monotone A := by
    intro i j hij ω
    rintro ⟨t,ht,h⟩
    exact ⟨t, ⟨ht.1, ht.2.trans hij⟩, h⟩
  have hb : μ (⋃ n, A n) ≤ ENNReal.ofReal α := by
    rw [hA.measure_iUnion]
    exact iSup_le (st_normal_finite hG hStop hBound hl ha ha' hr hp hm)
  let G := {ω | ∀ t : ℕ, 1 ≤ t → |S t ω| < stNormal l α ρ (V t ω)}
  have hcover : Set.univ ⊆ G ∪ ⋃ n, A n := by
    intro ω _
    by_cases hg : ω ∈ G
    · exact Or.inl hg
    refine Or.inr ?_
    change ¬ ∀ t : ℕ, 1 ≤ t → |S t ω| < stNormal l α ρ (V t ω) at hg
    obtain ⟨t,h⟩ := not_forall.mp hg
    have ht := Classical.byContradiction (fun hn : ¬ 1 ≤ t => h (fun x => (hn x).elim))
    exact Set.mem_iUnion.mpr ⟨t, t, ⟨ht, le_rfl⟩, le_of_not_gt (fun x => h (fun _ => x))⟩
  rw [ENNReal.ofReal_sub _ ha.le, ENNReal.ofReal_one]
  refine tsub_le_iff_right.mpr ?_
  rw [← measure_univ (μ := μ)]
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hb))

theorem prove_claim_2 : claim_2 := st_normal_all st_integral st_stopped st_threshold

end Audit.A11411
