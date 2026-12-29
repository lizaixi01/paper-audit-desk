import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.Independence.Integration

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10677

open Finset Filter Topology Real

-- The Bernoulli divergence below is used on interior second arguments.
-- Equal endpoints are assigned zero. Other infinite values are excluded
-- by feasible54, and the reciprocal of infinity is zero in rate54.
noncomputable def kl54 (x q : ℝ) : ℝ :=
  x * Real.log (x/q) + (1-x) * Real.log ((1-x)/(1-q))

noncomputable def tilt54 (p q x : ℝ) : ℝ :=
  x * Real.log (p/q) + (1-x) * Real.log ((1-p)/(1-q))

noncomputable def rate54 (u v : ℝ) : ℝ :=
  if v = 1 then 0 else 1 / kl54 u v

noncomputable def budget54 (t : ℕ) : ℝ :=
  Real.log t + 3 * Real.log (Real.log t)

def feasible54 (t s : ℕ) (x q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ((0 < q ∧ q < 1) ∨ q = x) ∧ (s : ℝ) * kl54 x q ≤ budget54 t

noncomputable def empirical54 (u : ℕ → ℝ) (s : ℕ) : ℝ :=
  (∑ i ∈ range s, u i) / s

-- Time and sample indices in arrays start at zero. The confidence budget
-- for action j is evaluated at paper time j+1, before observing that action.
def cnt54 {K : ℕ} (A : ℕ → Fin K) (a : Fin K) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if A i = a then 1 else 0

def admissible54 {K : ℕ} (n : ℕ) (X : Fin K → ℕ → ℝ) (A : ℕ → Fin K) : Prop :=
  (∀ i (h : i < K), i < n → A i = ⟨i,h⟩) ∧
  -- At t = 2 with only one arm the budget is negative and there is
  -- no decision to make. The only arm must be played in that case.
  ∀ j, j < n → K ≤ j → 3 ≤ j+1 → ∃ z : ℝ,
    feasible54 (j+1) (cnt54 A (A j) j)
      (empirical54 (X (A j)) (cnt54 A (A j) j)) z ∧
    ∀ b : Fin K, ∀ q : ℝ, feasible54 (j+1) (cnt54 A b j)
      (empirical54 (X b) (cnt54 A b j)) q → q ≤ z

noncomputable def bet54 (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∏ i ∈ range s, Real.exp (tilt54 p q (u i))

noncomputable def pot54 (B : Finset ℝ) (q δ : ℝ) (u : ℕ → ℝ) (s : ℕ) : ℝ :=
  Real.exp (-δ * (s : ℝ)) * ∑ p ∈ B, bet54 p q u s



open MeasureTheory ProbabilityTheory

def draw54 {K : ℕ} {Ω : Type} (A : ℕ → Ω → Fin K) (a : Fin K)
    (n i : ℕ) (ω : Ω) : ℝ :=
  if i < cnt54 (fun j => A j ω) a n then 1 else 0

-- A reward table is indexed by the arm and the draw number for that arm.
-- The loss compares the rewards of always drawing b with the realized rewards.
noncomputable def regret54 {K : ℕ} {Ω : Type} (X : Fin K → ℕ → Ω → ℝ)
    (A : ℕ → Ω → Fin K) (b : Fin K) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, X b i ω) -
    ∑ a : Fin K, ∑ i ∈ range (cnt54 (fun j => A j ω) a n), X a i ω

noncomputable def meanN54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Ω → Fin K) (a : Fin K) (n : ℕ) : ℝ :=
  ∫ ω, (cnt54 (fun j => A j ω) a n : ℝ) ∂P


noncomputable abbrev infoFresh54 {K : ℕ} {Ω : Type} {S : Type*} [MeasurableSpace S]
    (U : Ω → S) (X : Fin K → ℕ → Ω → ℝ) : Option (Fin K × ℕ) → MeasurableSpace Ω
  | none => MeasurableSpace.comap U inferInstance
  | some p => MeasurableSpace.comap (X p.1 p.2) inferInstance

def noPeek54 {K : ℕ} {Ω : Type} {S : Type*} [MeasurableSpace S]
    (U : Ω → S) (X : Fin K → ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) : Prop :=
  ∀ (a : Fin K) (n i : ℕ),
    Measurable[⨆ j ∈ ({some (a,i)} : Set (Option (Fin K × ℕ)))ᶜ, infoFresh54 U X j]
      (draw54 A a n i)

theorem infoLeFresh54 {K : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {S : Type*} [MeasurableSpace S] (U : Ω → S) (X : Fin K → ℕ → Ω → ℝ)
    (mu : Measurable U) (mx : ∀ a i, Measurable (X a i)) :
    ∀ j, infoFresh54 U X j ≤ m
  | none => mu.comap_le
  | some p => (mx p.1 p.2).comap_le

theorem armIndepFresh54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {S : Type*} [MeasurableSpace S] (P : Measure Ω)
    (U : Ω → S) (X : Fin K → ℕ → Ω → ℝ) (joint : iIndep (infoFresh54 U X) P) :
    ∀ a, iIndepFun (X a) P := by
  intro a
  have hi : Function.Injective (fun i : ℕ => some (a,i)) := by
    intro i j h
    exact congrArg Prod.snd (Option.some.inj h)
  exact joint.precomp hi

theorem freshOfNoPeek54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {S : Type*} [MeasurableSpace S] (P : Measure Ω)
    (U : Ω → S) (X : Fin K → ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (mu : Measurable U) (mx : ∀ a i, Measurable (X a i))
    (joint : iIndep (infoFresh54 U X) P) (hp : noPeek54 U X A) :
    ∀ a n i, IndepFun (draw54 A a n i) (X a i) P := by
  intro a n i
  have hd := indep_iSup_of_disjoint (infoLeFresh54 U X mu mx) joint
    (T := ({some (a,i)} : Set (Option (Fin K × ℕ)))) disjoint_compl_left
  have he : (⨆ j ∈ ({some (a,i)} : Set (Option (Fin K × ℕ))), infoFresh54 U X j) =
      infoFresh54 U X (some (a,i)) := by simp
  rw [he] at hd
  exact indep_of_indep_of_le_left hd (hp a n i).comap_le

theorem cntMeasFresh54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {S : Type*} [MeasurableSpace S] (U : Ω → S)
    (X : Fin K → ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (mu : Measurable U) (mx : ∀ a i, Measurable (X a i)) (hp : noPeek54 U X A) :
    ∀ a n, Measurable (fun ω => cnt54 (fun j => A j ω) a n) := by
  intro a n
  refine measurable_of_Ioi fun i => ?_
  have hd : Measurable (draw54 A a n i) :=
    Measurable.of_comap_le ((hp a n i).comap_le.trans
      (iSup_le fun j => iSup_le fun _ => infoLeFresh54 U X mu mx j))
  have heq : (fun ω => cnt54 (fun j => A j ω) a n) ⁻¹' Set.Ioi i =
      draw54 A a n i ⁻¹' {(1 : ℝ)} := by
    ext ω
    simp [draw54]
  rw [heq]
  exact hd (measurableSet_singleton _)


def observedCausal54 {K : ℕ} {Ω : Type}
    (X : Fin K → ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) : Fin K × ℝ :=
  (A t ω, X (A t ω) (cnt54 (fun j => A j ω) (A t ω) t) ω)

def history54 {K : ℕ} {Ω : Type} {S : Type*} [MeasurableSpace S]
    (U : Ω → S) (X : Fin K → ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) : Prop :=
  ∃ policy : (j : ℕ) → S → (Fin j → Fin K × ℝ) → Fin K,
    (∀ j, Measurable (Function.uncurry (policy j))) ∧
    ∀ j ω, A j ω = policy j (U ω) (fun t => observedCausal54 X A t.val ω)

theorem stoppedCausal54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {S : Type*} [MeasurableSpace S] (U : Ω → S)
    (X : Fin K → ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (a : Fin K) (i : ℕ)
    (hp : history54 U X A) (mu : Measurable U)
    (mx : ∀ b k, (b,k) ≠ (a,i) → Measurable (X b k)) (n : ℕ) :
    MeasurableSet {ω | cnt54 (fun j => A j ω) a n ≤ i} ∧
      ∃ Y : ℕ → Ω → Fin K × ℝ, (∀ t, Measurable (Y t)) ∧
        ∀ t, t < n → ∀ ω, cnt54 (fun j => A j ω) a n ≤ i →
          Y t ω = observedCausal54 X A t ω := by
  obtain ⟨policy, mp, ha⟩ := hp
  induction n with
  | zero =>
    refine ⟨by simp [cnt54], fun _ _ => (a,0), fun _ => measurable_const, ?_⟩
    intro t ht
    exact (Nat.not_lt_zero t ht).elim
  | succ n ih =>
    obtain ⟨hm, Y, my, hy⟩ := ih
    let B : Ω → Fin K := fun ω => policy n (U ω) (fun t => Y t.val ω)
    have mb : Measurable B := by
      have mh : Measurable (fun ω (t : Fin n) => Y t.val ω) :=
        Measurable.of_eval fun t => my t.val
      exact (mp n).comp (mu.prodMk mh)
    have hb (ω : Ω) (hω : cnt54 (fun j => A j ω) a n ≤ i) : B ω = A n ω := by
      rw [ha n ω]
      exact congrArg (policy n (U ω)) (funext fun t => hy t.val t.isLt ω hω)
    let d : Ω → Fin K × ℕ :=
      fun ω => (B ω, cnt54 (fun t => (Y t ω).1) (B ω) n)
    have md : Measurable d := by
      refine mb.prodMk ?_
      unfold cnt54
      apply Finset.measurable_fun_sum
      intro t _
      exact Measurable.ite (measurableSet_eq_fun (my t).fst mb)
        measurable_const measurable_const
    have hd (ω : Ω) (hω : cnt54 (fun j => A j ω) a n ≤ i) :
        d ω = (A n ω, cnt54 (fun j => A j ω) (A n ω) n) := by
      simp only [d, hb ω hω, Prod.mk.injEq, true_and, cnt54]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hy t (mem_range.mp ht) ω hω]
      rfl
    have heq : {ω | cnt54 (fun j => A j ω) a (n+1) ≤ i} =
        {ω | cnt54 (fun j => A j ω) a n ≤ i} ∩ (d ⁻¹' {(a,i)})ᶜ := by
      ext ω
      have hstep : cnt54 (fun j => A j ω) a (n+1) =
          cnt54 (fun j => A j ω) a n + (if A n ω = a then 1 else 0) := by
        simp only [cnt54, Finset.sum_range_succ]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_singleton_iff, hstep]
      by_cases hω : cnt54 (fun j => A j ω) a n ≤ i
      · rw [hd ω hω, Prod.mk.injEq]
        by_cases h : A n ω = a <;> simp [h]
        omega
      · omega
    have hprev (ω : Ω) (hω : cnt54 (fun j => A j ω) a (n+1) ≤ i) :
        cnt54 (fun j => A j ω) a n ≤ i ∧ d ω ≠ (a,i) := by
      change ω ∈ {ω | cnt54 (fun j => A j ω) a n ≤ i} ∩ (d ⁻¹' {(a,i)})ᶜ
      rw [← heq]
      exact hω
    let Z : (Fin K × ℕ) × Ω → ℝ :=
      fun p => if p.1 = (a,i) then 0 else X p.1.1 p.1.2 p.2
    have mz : Measurable Z := by
      apply measurable_from_prod_countable_right
      intro p
      by_cases h : p = (a,i)
      · simp only [Z, h, ite_true]
        exact measurable_const
      · simp only [Z, ite_eq_right h]
        exact mx p.1 p.2 h
    refine ⟨heq.symm ▸ hm.inter (md (measurableSet_singleton _)).compl,
      (fun t ω => if t = n then ((d ω).1, Z (d ω, ω)) else Y t ω), ?_, ?_⟩
    · intro t
      by_cases h : t = n
      · simp only [ite_eq_left h]
        exact md.fst.prodMk (mz.comp (md.prodMk measurable_id))
      · simp only [ite_eq_right h]
        exact my t
    · intro t ht ω hω
      obtain ⟨hle, hne⟩ := hprev ω hω
      by_cases h : t = n
      · subst t
        simp only [ite_true, Z, ite_eq_right hne]
        rw [hd ω hle]
        rfl
      · simp only [ite_eq_right h]
        exact hy t (by omega) ω hle

theorem noPeekOfHistory54 {K : ℕ} {Ω : Type} {S : Type*} [MeasurableSpace S]
    (U : Ω → S) (X : Fin K → ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hp : history54 U X A) : noPeek54 U X A := by
  intro a n i
  let _ : MeasurableSpace Ω :=
    ⨆ j ∈ ({some (a,i)} : Set (Option (Fin K × ℕ)))ᶜ, infoFresh54 U X j
  have mu : Measurable U := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le none (le_iSup_of_le (by simp) le_rfl)
  have mx (b : Fin K) (k : ℕ) (h : (b,k) ≠ (a,i)) : Measurable (X b k) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le (some (b,k)) (le_iSup_of_le (by simp [h]) le_rfl)
  have hm := (stoppedCausal54 U X A a i hp mu mx n).1
  have hlt : MeasurableSet {ω | i < cnt54 (fun j => A j ω) a n} := by
    simpa only [Set.compl_ofPred, not_le] using hm.compl
  exact Measurable.ite hlt measurable_const measurable_const


-- Section 3, Theorem 1 (desk label Theorem 3.1). The first argument of
-- A is the horizon. A single policy can also be used at every horizon.
-- We state limsup ≤ L by eventual upper bounds for EVERY real d > L.
-- This rules out divergence to +∞ without totalizing a real supremum.
-- [REPAIR] IMPLICIT_GUARD At K = 1 the unique action is forced at t = 2,
-- where the log-log budget would make the displayed maximum empty.
def claim_1 : Prop :=
  ∀ (K : ℕ) (Ω S : Type) [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → S)
    (X : Fin K → ℕ → Ω → ℝ) (A : ℕ → ℕ → Ω → Fin K)
    (μ : Fin K → ℝ) (b : Fin K),
    Measurable U →
    (∀ a i, Measurable (X a i)) →
    (∀ a i ω, X a i ω ∈ Set.Icc (0 : ℝ) 1) →
    (∀ a i, (∫ ω, X a i ω ∂P) = μ a) →
    iIndep (infoFresh54 U X) P →
    (∀ n, history54 U X (A n)) →
    (∀ n ω, admissible54 n (fun c i => X c i ω) (fun j => A n j ω)) →
    (∀ a, μ a ≤ μ b) →
    ∀ d : ℝ, (∑ a ∈ univ.filter (fun a => μ a < μ b), (μ b - μ a) * rate54 (μ a) (μ b)) < d →
      ∀ᶠ n : ℕ in atTop, (∫ ω, regret54 X (A n) b n ω ∂P) / Real.log (n : ℝ) ≤ d


theorem logLower54Scalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h | ha'
  · rw [← h, zero_mul]
    exact sub_lt_self _ hb
  have hdiv : b / a ≠ 1 := fun e => hne ((div_eq_one_iff_eq ha'.ne').mp e).symm
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hb ha') hdiv) ha'
  rw [mul_sub, mul_div_cancel₀ _ ha'.ne', mul_one, Real.log_div hb.ne' ha'.ne'] at h
  rw [Real.log_div ha'.ne' hb.ne']
  linarith only [h]

theorem klPos54 {p q : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
    (hne : p ≠ q) : 0 < kl54 p q := by
  have hne' : 1 - p ≠ 1 - q := fun e => hne (by linarith only [e])
  have h := add_lt_add (logLower54Scalar hp hq hne)
    (logLower54Scalar (sub_nonneg.mpr hp1.le) (sub_pos.mpr hq1) hne')
  unfold kl54
  linarith only [h]

theorem logSplit54Scalar {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    a * Real.log (a / b) + a * Real.log (b / c) = a * Real.log (a / c) := by
  rcases ha.eq_or_lt with h | ha'
  · rw [← h, zero_mul, zero_mul, zero_mul, add_zero]
  rw [Real.log_div ha'.ne' hb.ne', Real.log_div hb.ne' hc.ne', Real.log_div ha'.ne' hc.ne']
  ring

theorem klGap54 {x q v : ℝ} (hx : 0 ≤ x) (hxq : x ≤ q) (hq : 0 < q)
    (hqv : q < v) (hv : v < 1) : kl54 x q + kl54 q v ≤ kl54 x v := by
  have hv0 := hq.trans hqv
  have hq1 := hqv.trans hv
  have hlo := Real.log_neg (div_pos hq hv0) ((div_lt_one hv0).mpr hqv)
  have hhi := Real.log_pos ((one_lt_div (sub_pos.mpr hv)).mpr (sub_lt_sub_left hqv 1))
  calc
    _ ≤ kl54 x q + tilt54 q v x := by
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonpos_right hxq hlo.le)
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hxq 1) hhi.le))
    _ = kl54 x v := by
      unfold kl54 tilt54
      rw [add_add_add_comm, logSplit54Scalar hx hq hv0,
        logSplit54Scalar (sub_nonneg.mpr (hxq.trans hq1.le)) (sub_pos.mpr hq1) (sub_pos.mpr hv)]

theorem klMove54 {x r q z : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr : 0 < r)
    (hrq : r < q) (hqz : q ≤ z) (hz : z < 1) : kl54 r q ≤ kl54 x z := by
  have hq := hr.trans hrq
  have hq1 := hqz.trans_lt hz
  have hxq := hxr.trans hrq.le
  calc
    _ ≤ kl54 x q := by
      rcases hxr.eq_or_lt with e | h
      · rw [e]
      have hpos := klPos54 hx (hxq.trans_lt hq1) hr (hrq.trans hq1) h.ne
      exact le_trans (le_add_of_nonneg_left hpos.le) (klGap54 hx hxr hr hrq hq1)
    _ ≤ kl54 x z := by
      rcases hqz.eq_or_lt with e | h
      · rw [e]
      have hpos := klPos54 hq.le hq1 (hq.trans h) hz h.ne
      exact le_trans (le_add_of_nonneg_right hpos.le) (klGap54 hx hxq hq h hz)

theorem tiltUp54 {w r x : ℝ} (hw : 0 < w) (hwr : w < r) (hr : r < 1)
    (hrx : r ≤ x) : kl54 r w ≤ tilt54 r w x := by
  have h₁ := Real.log_pos ((one_lt_div hw).mpr hwr)
  have h₂ := Real.log_neg (div_pos (sub_pos.mpr hr) (sub_pos.mpr (hwr.trans hr)))
    ((div_lt_one (sub_pos.mpr (hwr.trans hr))).mpr (sub_lt_sub_left hwr 1))
  exact add_le_add (mul_le_mul_of_nonneg_right hrx h₁.le)
    (mul_le_mul_of_nonpos_right (sub_le_sub_left hrx 1) h₂.le)



theorem logLowerPath {j : ℕ} (hj : 3 ≤ j) : 1 ≤ Real.log (j : ℝ) := by
  have hc : (3 : ℝ) ≤ j := by exact_mod_cast hj
  exact (Real.le_log_iff_exp_le ((by norm_num : (0 : ℝ) < 3).trans_le hc)).2
    (Real.exp_one_lt_three.le.trans hc)

theorem budgetFloor54 {j : ℕ} (hj : 3 ≤ j) : Real.log (j : ℝ) ≤ budget54 j := by
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    (Real.log_nonneg (logLowerPath hj)))

theorem budgetMonoPath {j n : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n) :
    budget54 j ≤ budget54 n := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hlog := Real.log_le_log hj' (show (j : ℝ) ≤ n by exact_mod_cast hjn)
  exact add_le_add hlog (mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans_le (logLowerPath hj)) hlog) (by norm_num))

theorem cntLePath {K : ℕ} (A : ℕ → Fin K) (a : Fin K) (j : ℕ) : cnt54 A a j ≤ j := by
  unfold cnt54
  calc
    _ ≤ ∑ _i ∈ range j, (1 : ℕ) := Finset.sum_le_sum fun i _ => by split <;> simp
    _ = j := by simp

theorem path54 {K : ℕ} (a b : Fin K) (A : ℕ → Fin K) (D : ℝ) (hD : 0 < D)
    (L H : ℕ → ℝ) (hL : ∀ s, 0 ≤ L s) (hH : ∀ s, 0 ≤ H s)
    (n : ℕ) (step : ∀ j, j < n → 3 ≤ j → K ≤ j → A j = a →
      (j : ℝ) + 1 ≤ L (cnt54 A b j) ∨
      (cnt54 A a j : ℝ) * D ≤ budget54 (j+1) ∨ 1 ≤ H (cnt54 A a j))
    (hn : 3 ≤ n) :
    (cnt54 A a n : ℝ) ≤ ((K : ℝ) + 3 + budget54 n / D) +
      (∑ s ∈ range n, L s) + ∑ s ∈ range n, H s := by
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hB : 0 ≤ budget54 n / D :=
    div_nonneg ((zero_le_one.trans (logLowerPath hn)).trans (budgetFloor54 hn)) hD.le
  have hLs : 0 ≤ ∑ s ∈ range n, L s := Finset.sum_nonneg fun s _ => hL s
  have bound : ∀ j : ℕ, j ≤ n → (cnt54 A a j : ℝ) ≤
      ((K : ℝ) + 3 + budget54 n / D) + (∑ s ∈ range n, L s) +
      ∑ s ∈ range (cnt54 A a j), H s := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [cnt54, range_zero, sum_empty, Nat.cast_zero]
      linarith only [hK, hB, hLs]
    | succ j ih =>
      intro hj
      have prev := ih (Nat.le_of_succ_le hj)
      have count : cnt54 A a (j+1) = cnt54 A a j + (if A j = a then 1 else 0) := by
        unfold cnt54
        rw [sum_range_succ]
      by_cases ha : A j = a
      · rw [count, ite_eq_left ha, Nat.cast_add, Nat.cast_one, sum_range_succ]
        have hc : (cnt54 A a j : ℝ) ≤ (j : ℝ) := by exact_mod_cast cntLePath A a j
        have hs : 0 ≤ ∑ s ∈ range (cnt54 A a j), H s := Finset.sum_nonneg fun s _ => hH s
        have ht := hH (cnt54 A a j)
        by_cases hok : 3 ≤ j ∧ K ≤ j
        · rcases step j hj hok.1 hok.2 ha with h | h | h
          · have hsingle : L (cnt54 A b j) ≤ ∑ s ∈ range n, L s :=
              Finset.single_le_sum (f := L) (fun s _ => hL s)
                (mem_range.mpr ((cntLePath A b j).trans_lt hj))
            linarith only [hc, h, hsingle, hK, hB, hs, ht]
          · have hm : (cnt54 A a j : ℝ) ≤ budget54 n / D :=
              (le_div_iff₀ hD).mpr (h.trans (budgetMonoPath (Nat.le_succ_of_le hok.1) hj))
            linarith only [hm, hK, hLs, hs, ht]
          · linarith only [prev, h]
        · have hj' : (j : ℝ) + 1 ≤ (K : ℝ) + 3 := by
            exact_mod_cast (by omega : j + 1 ≤ K + 3)
          linarith only [hc, hj', hB, hLs, hs, ht]
      · rw [count, ite_eq_right ha, Nat.add_zero]
        exact prev
  exact (bound n le_rfl).trans (add_le_add (le_refl _)
    (Finset.sum_le_sum_of_subset_of_nonneg (range_mono (cntLePath A a n)) (fun s _ _ => hH s)))


theorem empiricalMem54 (u : ℕ → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    empirical54 u s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold empirical54
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hu i).1) (by positivity), ?_⟩
  by_cases hs : s = 0
  · simp [hs]
  have hs' : 0 < (s : ℝ) := by positivity
  apply (div_le_iff₀ hs').2
  calc
    ∑ i ∈ range s, u i ≤ ∑ _i ∈ range s, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => (hu i).2
    _ = 1 * (s : ℝ) := by simp

theorem expTiltBet (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) :
    bet54 p q u s = Real.exp ((s : ℝ) * tilt54 p q (empirical54 u s)) := by
  have havg : (s : ℝ) * empirical54 u s = ∑ i ∈ range s, u i := by
    by_cases hs : s = 0
    · simp [hs]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs)
  unfold bet54
  rw [← Real.exp_sum]
  unfold tilt54
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [mul_add, ← mul_assoc, havg, ← mul_assoc, mul_sub, mul_one, havg]

theorem nonnegBet (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) : 0 ≤ bet54 p q u s := by
  rw [expTiltBet]
  exact (Real.exp_pos _).le

theorem potNonneg54 (B : Finset ℝ) (q δ : ℝ) (u : ℕ → ℝ) (s : ℕ) :
    0 ≤ pot54 B q δ u s := by
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun p _ => nonnegBet p q u s)

theorem potDominates54 {B : Finset ℝ} {b : ℝ} (hb : b ∈ B) (q δ : ℝ)
    (u : ℕ → ℝ) (s : ℕ) (r : ℝ) (hr : r + δ ≤ tilt54 b q (empirical54 u s)) :
    Real.exp ((s : ℝ) * r) ≤ pot54 B q δ u s := by
  unfold pot54
  calc
    Real.exp ((s : ℝ) * r) ≤ Real.exp (-δ * (s : ℝ)) * bet54 b q u s := by
      rw [expTiltBet, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) s)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun p _ => nonnegBet p q u s) hb) (Real.exp_pos _).le



lemma continuousTermCover {a : ℝ} (ha : 0 < a) :
    Continuous (fun x : ℝ => x * Real.log (x / a)) := by
  have h : Continuous (fun x : ℝ => a * (x / a * Real.log (x / a))) :=
    continuous_const.mul (Real.continuous_mul_log.comp (continuous_id'.div_const a))
  simpa only [← mul_assoc, mul_div_cancel₀ _ ha.ne'] using h

lemma zeroTiltCover {q v δ : ℝ} (hv0 : 0 < v) (hv : v < 1)
    (h : kl54 0 q + δ < kl54 0 v) :
    ∃ b ∈ Set.Ioo 0 v, kl54 0 q + δ < tilt54 b v 0 := by
  have hc : ContinuousAt (fun b : ℝ => Real.log ((1 - b) / (1 - v))) 0 := by
    apply ContinuousAt.log
    · exact ((continuous_const.sub continuous_id').div_const (1 - v)).continuousAt
    · exact div_ne_zero (by simp) (sub_pos.mpr hv).ne'
  have h0 : kl54 0 q + δ < Real.log ((1 - 0) / (1 - v)) := by
    simpa only [kl54, zero_mul, zero_add, sub_zero, one_mul] using h
  have hp : ∀ᶠ b : ℝ in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  have hl : ∀ᶠ b : ℝ in 𝓝[>] (0 : ℝ), b < v :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hv0)
  have ht : ∀ᶠ b : ℝ in 𝓝[>] (0 : ℝ), kl54 0 q + δ < Real.log ((1 - b) / (1 - v)) :=
    eventually_nhdsWithin_of_eventually_nhds (hc.tendsto.eventually_const_lt h0)
  obtain ⟨b, hb, hbt⟩ := ((hp.and hl).and ht).exists
  refine ⟨b, hb, ?_⟩
  simpa only [tilt54, zero_mul, zero_add, sub_zero, one_mul] using hbt

theorem cover54 {q v δ : ℝ} (hq : 0 < q) (hqv : q < v) (hv : v < 1) (hd : 0 < δ)
    (gap : ∀ x : ℝ, 0 ≤ x → x ≤ q → kl54 x q + 2 * δ ≤ kl54 x v) :
    ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b ∧ b < v) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ q → ∃ b ∈ B, kl54 x q + δ ≤ tilt54 b v x := by
  have hk : Continuous (fun x : ℝ => kl54 x q) :=
    (continuousTermCover hq).add
      ((continuousTermCover (sub_pos.mpr (hqv.trans hv))).comp (continuous_const.sub continuous_id'))
  let U := fun b : ℝ => {x : ℝ | kl54 x q + δ < tilt54 b v x}
  have ho : ∀ b ∈ Set.Ioo 0 v, IsOpen (U b) := by
    intro b _
    have ht : Continuous (tilt54 b v) :=
      (continuous_id'.mul continuous_const).add
        ((continuous_const.sub continuous_id').mul continuous_const)
    exact isOpen_lt (hk.add continuous_const) ht
  have hcov : Set.Icc 0 q ⊆ ⋃ b ∈ Set.Ioo 0 v, U b := by
    intro x hx
    have ht : kl54 x q + δ < kl54 x v := by linarith [gap x hx.1 hx.2]
    apply Set.mem_iUnion₂.mpr
    rcases hx.1.eq_or_lt with he | hp
    · subst x
      obtain ⟨b, hb, hbt⟩ := zeroTiltCover (hq.trans hqv) hv ht
      exact ⟨b, hb, hbt⟩
    · exact ⟨x, ⟨hp, hx.2.trans_lt hqv⟩, ht⟩
  obtain ⟨S, hs, hf, hsub⟩ := isCompact_Icc.elim_finite_subcover_image ho hcov
  refine ⟨hf.toFinset, fun b hb => hs (hf.mem_toFinset.mp hb), ?_⟩
  intro x hx hxq
  obtain ⟨b, hb, ht⟩ := Set.mem_iUnion₂.mp (hsub ⟨hx, hxq⟩)
  exact ⟨b, hf.mem_toFinset.mpr hb, le_of_lt ht⟩



open MeasureTheory

theorem tiltChordMGF54 {p q x : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (tilt54 p q x) ≤ x * (p/q) + (1-x) * ((1-p)/(1-q)) := by
  have h := convexOn_exp.2 (Set.mem_univ (Real.log (p/q)))
    (Set.mem_univ (Real.log ((1-p)/(1-q)))) hx.1 (sub_nonneg.mpr hx.2)
    (by ring)
  simpa only [tilt54, smul_eq_mul, Real.exp_log (div_pos hp hq),
    Real.exp_log (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1))] using h

theorem tiltMeanMGF54 {p q x : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (dir : (p ≤ q ∧ q ≤ x) ∨ (q ≤ p ∧ x ≤ q)) :
    x * (p/q) + (1-x) * ((1-p)/(1-q)) ≤ 1 := by
  have hs : (p-q) * (x-q) ≤ 0 := by
    rcases dir with ⟨h, k⟩ | ⟨h, k⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr k)
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr k)
  calc
    _ = 1 + (p-q) * (x-q) / (q * (1-q)) := by
      field_simp [hq.ne', (sub_pos.mpr hq1).ne']
      ring
    _ ≤ 1 := add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg hs (mul_nonneg hq.le (sub_nonneg.mpr hq1.le)))

theorem tiltIntegral54 {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : Ω → ℝ) (hm : Measurable X)
    (hx : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1)
    (dir : (p ≤ q ∧ q ≤ ∫ ω, X ω ∂P) ∨ (q ≤ p ∧ (∫ ω, X ω ∂P) ≤ q)) :
    MeasureTheory.Integrable (fun ω => Real.exp (tilt54 p q (X ω))) P ∧
    (∫ ω, Real.exp (tilt54 p q (X ω)) ∂P) ≤ 1 := by
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const _
  have hX : Integrable X P := h1.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun ω => (hx ω).1) (ae_of_all _ fun ω => (hx ω).2)
  have ha := hX.mul_const (p/q)
  have hb := (h1.sub' hX).mul_const ((1-p)/(1-q))
  have hdom : Integrable (fun ω => X ω * (p/q) + (1-X ω) * ((1-p)/(1-q))) P :=
    ha.add hb
  have hle : ∀ ω, Real.exp (tilt54 p q (X ω)) ≤
      X ω * (p/q) + (1-X ω) * ((1-p)/(1-q)) :=
    fun ω => tiltChordMGF54 hp hp1 hq hq1 (hx ω)
  have hc : Continuous (fun x => Real.exp (tilt54 p q x)) := by
    unfold tilt54
    fun_prop
  have hi : Integrable (fun ω => Real.exp (tilt54 p q (X ω))) P :=
    hdom.mono_nonneg (hc.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.exp_pos _).le) (ae_of_all _ hle)
  refine ⟨hi, (integral_mono hi hdom hle).trans ?_⟩
  rw [integral_add ha hb, integral_mul_const, integral_mul_const,
    integral_sub h1 hX, integral_const, probReal_univ, one_smul]
  exact tiltMeanMGF54 hq hq1 dir



open MeasureTheory ProbabilityTheory

lemma rangeIntegral54Product {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Y i))
    (hi : iIndepFun Y P) (hn : ∀ i ω, 0 ≤ Y i ω)
    (hy : ∀ i, Integrable (Y i) P ∧ (∫ ω, Y i ω ∂P) ≤ 1) (s : ℕ) :
    Integrable (∏ i ∈ range s, Y i) P ∧
    (∫ ω, (∏ i ∈ range s, Y i) ω ∂P) ≤ 1 := by
  induction s with
  | zero =>
    rw [range_zero, prod_empty]
    refine ⟨integrable_const (1 : ℝ), ?_⟩
    simp
  | succ s ih =>
    rw [prod_range_succ]
    have hind := hi.indepFun_prod_range_succ hm s
    refine ⟨hind.integrable_mul ih.1 (hy s).1, ?_⟩
    rw [hind.integral_mul_eq_mul_integral ih.1.aestronglyMeasurable
      (hy s).1.aestronglyMeasurable]
    exact (mul_le_mul_of_nonneg_right ih.2 (integral_nonneg (hn s))).trans
      (by simpa only [one_mul] using (hy s).2)

theorem potSumIntegral54 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (B : Finset ℝ) (q δ : ℝ) (hd : 0 < δ)
    (mgf : ∀ p ∈ B, ∀ i : ℕ, Integrable (fun ω => Real.exp (tilt54 p q (X i ω))) P ∧
      (∫ ω, Real.exp (tilt54 p q (X i ω)) ∂P) ≤ 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      Integrable (fun ω => ∑ s ∈ range n, pot54 B q δ (fun i => X i ω) s) P ∧
      (∫ ω, (∑ s ∈ range n, pot54 B q δ (fun i => X i ω) s) ∂P) ≤ C := by
  have hbet : ∀ p ∈ B, ∀ s : ℕ,
      Integrable (fun ω => bet54 p q (fun i => X i ω) s) P ∧
      (∫ ω, bet54 p q (fun i => X i ω) s ∂P) ≤ 1 := by
    intro p hp s
    let g : ℝ → ℝ := fun x => Real.exp (tilt54 p q x)
    have mg : Measurable g := by
      unfold g tilt54
      fun_prop
    let Y : ℕ → Ω → ℝ := fun i => g ∘ X i
    have hiY : iIndepFun Y P := hi.comp (γ := fun _ => ℝ) (fun _ => g) (fun _ => mg)
    have heq : (fun ω => bet54 p q (fun i => X i ω) s) = ∏ i ∈ range s, Y i := by
      funext ω
      rw [Finset.prod_apply]
      rfl
    rw [heq]
    exact rangeIntegral54Product P Y (fun i => mg.comp (hm i)) hiY
      (fun _ _ => (Real.exp_pos _).le) (mgf p hp) s
  have hpot : ∀ s : ℕ, Integrable (fun ω => pot54 B q δ (fun i => X i ω) s) P ∧
      (∫ ω, pot54 B q δ (fun i => X i ω) s ∂P) ≤ Real.exp (-δ) ^ s * B.card := by
    intro s
    have hb : ∀ p ∈ B, Integrable (fun ω => bet54 p q (fun i => X i ω) s) P :=
      fun p hp => (hbet p hp s).1
    unfold pot54
    refine ⟨(integrable_finsetSum B hb).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum B hb, mul_comm (-δ), Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
    exact (Finset.sum_le_sum (fun p hp => (hbet p hp s).2)).trans (by simp)
  have hgeo := hasSum_geometric_of_lt_one (Real.exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  refine ⟨(1 - Real.exp (-δ))⁻¹ * B.card, fun n => ?_⟩
  have hs : ∀ s ∈ range n, Integrable (fun ω => pot54 B q δ (fun i => X i ω) s) P :=
    fun s _ => (hpot s).1
  refine ⟨integrable_finsetSum (range n) hs, ?_⟩
  rw [integral_finsetSum (range n) hs]
  refine (Finset.sum_le_sum (fun s _ => (hpot s).2)).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (hgeo.summable.sum_le_tsum (range n)
    (fun i _ => pow_nonneg (Real.exp_pos _).le i)).trans_eq hgeo.tsum_eq



theorem cntLeRegret54 {K : ℕ} (A : ℕ → Fin K) (a : Fin K) (n : ℕ) :
    cnt54 A a n ≤ n := by
  calc
    cnt54 A a n ≤ ∑ _i ∈ range n, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      split <;> simp
    _ = n := by simp

theorem cntInt54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → Fin K) (a : Fin K) (n : ℕ)
    (mc : Measurable (fun ω => cnt54 (fun j => A j ω) a n)) :
    Integrable (fun ω => (cnt54 (fun j => A j ω) a n : ℝ)) P := by
  refine Integrable.of_bound
    (((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp mc).aestronglyMeasurable)
    (n : ℝ) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (cntLeRegret54 _ a n)

theorem prefixRegret54 {K : ℕ} {Ω : Type} (A : ℕ → Ω → Fin K) (a : Fin K)
    (n : ℕ) (ω : Ω) (u : ℕ → ℝ) :
    (∑ i ∈ range n, draw54 A a n i ω * u i) =
      ∑ i ∈ range (cnt54 (fun j => A j ω) a n), u i := by
  have hfilter : (range n).filter (fun i => i < cnt54 (fun j => A j ω) a n) =
      range (cnt54 (fun j => A j ω) a n) := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (cntLeRegret54 _ a n), h⟩⟩
  simp only [draw54, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hfilter]

theorem sumMeanRegret54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → Fin K) (n : ℕ)
    (mc : ∀ a, Measurable (fun ω => cnt54 (fun j => A j ω) a n)) :
    (∑ a : Fin K, meanN54 P A a n) = (n : ℝ) := by
  have htot (ω : Ω) : (∑ a : Fin K, cnt54 (fun j => A j ω) a n) = n := by
    unfold cnt54
    rw [Finset.sum_comm]
    simp
  unfold meanN54
  rw [← integral_finsetSum univ (fun a _ => cntInt54 P A a n (mc a))]
  simp only [← Nat.cast_sum, htot]
  simp

theorem regretEq54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin K → ℕ → Ω → ℝ)
    (A : ℕ → Ω → Fin K) (μ : Fin K → ℝ) (b : Fin K)
    (mx : ∀ a i, Measurable (X a i))
    (bx : ∀ a i ω, X a i ω ∈ Set.Icc (0 : ℝ) 1)
    (ex : ∀ a i, (∫ ω, X a i ω ∂P) = μ a)
    (mc : ∀ a n, Measurable (fun ω => cnt54 (fun j => A j ω) a n))
    (fresh : ∀ a n i, IndepFun (draw54 A a n i) (X a i) P) (n : ℕ) :
    (∫ ω, regret54 X A b n ω ∂P) = ∑ a : Fin K, (μ b - μ a) * meanN54 P A a n := by
  have ix (a : Fin K) (i : ℕ) : Integrable (X a i) P := by
    refine Integrable.of_bound (mx a i).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bx a i ω).1]
    exact (bx a i ω).2
  have idraw (a : Fin K) (i : ℕ) : Integrable (draw54 A a n i) P := by
    have md : Measurable (draw54 A a n i) :=
      (measurable_of_countable (fun m : ℕ => if i < m then (1 : ℝ) else 0)).comp (mc a n)
    refine Integrable.of_bound md.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    unfold draw54
    split <;> simp
  have icost (a : Fin K) (i : ℕ) :
      Integrable (fun ω => draw54 A a n i ω * X a i ω) P :=
    (fresh a n i).integrable_mul (idraw a i) (ix a i)
  have hcost (a : Fin K) (i : ℕ) :
      (∫ ω, draw54 A a n i ω * X a i ω ∂P) = μ a * (∫ ω, draw54 A a n i ω ∂P) := by
    rw [(fresh a n i).integral_fun_mul_eq_mul_integral
      (idraw a i).aestronglyMeasurable (ix a i).aestronglyMeasurable, ex a i, mul_comm]
  have hcnt (a : Fin K) (ω : Ω) :
      (∑ i ∈ range n, draw54 A a n i ω) = (cnt54 (fun j => A j ω) a n : ℝ) := by
    simpa using prefixRegret54 A a n ω (fun _ => 1)
  have hmean (a : Fin K) :
      (∫ ω, ∑ i ∈ range n, draw54 A a n i ω * X a i ω ∂P) =
        μ a * meanN54 P A a n := by
    rw [integral_finsetSum (range n) (fun i _ => icost a i)]
    simp only [hcost, ← Finset.mul_sum]
    rw [← integral_finsetSum (range n) (fun i _ => idraw a i)]
    simp only [hcnt, meanN54]
  have hpref (a : Fin K) (ω : Ω) :
      (∑ i ∈ range (cnt54 (fun j => A j ω) a n), X a i ω) =
        ∑ i ∈ range n, draw54 A a n i ω * X a i ω :=
    (prefixRegret54 A a n ω (fun i => X a i ω)).symm
  have isum (a : Fin K) :
      Integrable (fun ω => ∑ i ∈ range n, draw54 A a n i ω * X a i ω) P :=
    integrable_finsetSum (range n) (fun i _ => icost a i)
  simp only [regret54, hpref]
  rw [integral_sub (integrable_finsetSum (range n) (fun i _ => ix b i))
    (integrable_finsetSum univ (fun a _ => isum a)),
    integral_finsetSum (range n) (fun i _ => ix b i),
    integral_finsetSum univ (fun a _ => isum a)]
  simp only [hmean, ex, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sumMeanRegret54 P A n (fun a => mc a n), mul_comm (n : ℝ)]



lemma mulLogDivRate (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.log_div hx hy, mul_sub]

lemma continuousFirstRate {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Continuous (fun x => kl54 x q) := by
  simp only [kl54, mulLogDivRate _ hq.ne', mulLogDivRate _ (sub_pos.mpr hq1).ne']
  have hc : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id'
  exact (Real.continuous_mul_log.sub (continuous_id'.mul continuous_const)).add
    ((Real.continuous_mul_log.comp hc).sub (hc.mul continuous_const))

lemma continuousSecondRate (u : ℝ) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    ContinuousAt (kl54 u) v := by
  have hc : ContinuousAt (fun y : ℝ => 1 - y) v :=
    continuousAt_const.sub continuousAt_id
  have h : ContinuousAt (fun y : ℝ => u * Real.log u - u * Real.log y +
      ((1-u) * Real.log (1-u) - (1-u) * Real.log (1-y))) v :=
    (continuousAt_const.sub (continuousAt_const.mul (Real.continuousAt_log hv.ne'))).add
      (continuousAt_const.sub (continuousAt_const.mul (hc.log (sub_pos.mpr hv1).ne')))
  apply h.congr
  filter_upwards [eventually_gt_nhds hv, eventually_lt_nhds hv1] with y hy hy1
  rw [kl54, mulLogDivRate _ hy.ne', mulLogDivRate _ (sub_pos.mpr hy1).ne']

lemma unboundedSecondRate {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (M : ℝ) :
    ∃ q : ℝ, r < q ∧ q < 1 ∧ M < kl54 r q := by
  let c := (M - r * Real.log r) / (1-r)
  have h1r : 0 < 1-r := sub_pos.mpr hr1
  have he : 0 < Real.exp c := Real.exp_pos c
  have hbound : 1 - (1-r) / Real.exp c < 1 := sub_lt_self _ (div_pos h1r he)
  obtain ⟨q, hq, hq1⟩ := exists_between (max_lt hr1 hbound)
  obtain ⟨hrq, hl⟩ := max_lt_iff.mp hq
  have hq0 := hr.trans hrq
  have hlog : r * Real.log r ≤ r * Real.log (r/q) := by
    apply mul_le_mul_of_nonneg_left _ hr.le
    exact Real.log_le_log hr ((le_div_iff₀ hq0).mpr (mul_le_of_le_one_right hr.le hq1.le))
  have hx : 1 - q < (1-r) / Real.exp c := by linarith
  have hy : Real.exp c < (1-r) / (1-q) := by
    rw [lt_div_iff₀ (sub_pos.mpr hq1), mul_comm]
    exact (lt_div_iff₀ he).mp hx
  have hz : c < Real.log ((1-r) / (1-q)) := by
    simpa only [Real.log_exp] using Real.log_lt_log he hy
  have ht := (div_lt_iff₀ h1r).mp hz
  refine ⟨q, hrq, hq1, ?_⟩
  unfold kl54
  linarith only [ht, hlog]

theorem approxRate54 {u v d : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hp : v < 1 → 0 < kl54 u v) (hd : rate54 u v < d) :
    ∃ r q : ℝ, u < r ∧ r < q ∧ q < v ∧ 0 < kl54 r q ∧ 1 / kl54 r q < d := by
  have hd0 : 0 < d := by
    refine lt_of_le_of_lt ?_ hd
    unfold rate54
    split
    · exact le_rfl
    · rename_i h
      exact (one_div_pos.mpr (hp (lt_of_le_of_ne hv h))).le
  suffices hs : ∃ r q : ℝ, u < r ∧ r < q ∧ q < v ∧ 1 / d < kl54 r q by
    obtain ⟨r, q, hur, hrq, hqv, h⟩ := hs
    have hk := (one_div_pos.mpr hd0).trans h
    exact ⟨r, q, hur, hrq, hqv, hk, (one_div_lt hk hd0).mpr h⟩
  rcases hv.eq_or_lt with heq | hv1
  · subst v
    obtain ⟨r, hur, hr1⟩ := exists_between huv
    obtain ⟨q, hrq, hq1, hk⟩ := unboundedSecondRate (hu.trans_lt hur) hr1 (1/d)
    exact ⟨r, q, hur, hrq, hq1, hk⟩
  rw [rate54, ite_eq_right hv1.ne] at hd
  have hkl := (one_div_lt (hp hv1) hd0).mp hd
  have hq : ∀ᶠ q in 𝓝[<] v, u < q ∧ 1/d < kl54 u q :=
    ((eventually_gt_nhds huv).and
      ((continuousSecondRate u (hu.trans_lt huv) hv1).tendsto.eventually_const_lt hkl)).filter_mono
        nhdsWithin_le_nhds
  have hl : ∀ᶠ q in 𝓝[<] v, q < v := self_mem_nhdsWithin
  obtain ⟨q, hqv, huq, hkq⟩ := (hl.and hq).exists
  have hr : ∀ᶠ r in 𝓝[>] u, r < q ∧ 1/d < kl54 r q :=
    ((eventually_lt_nhds huq).and
      ((continuousFirstRate (hu.trans_lt huq) (hqv.trans hv1)).tendsto u
        |>.eventually_const_lt hkq)).filter_mono nhdsWithin_le_nhds
  have hg : ∀ᶠ r in 𝓝[>] u, u < r := self_mem_nhdsWithin
  obtain ⟨r, hur, hrq, hkr⟩ := (hg.and hr).exists
  exact ⟨r, q, hur, hrq, hqv, hkr⟩


theorem afterBudget54 (F : ℕ → ℝ) (D C d : ℝ) (hD : 0 < D) (hd : 1 / D < d)
    (h : ∀ n : ℕ, 3 ≤ n → F n ≤ C + budget54 n / D) :
    ∀ᶠ n : ℕ in atTop, F n / Real.log (n : ℝ) ≤ d := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => C / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hl : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have ht : Tendsto (fun n : ℕ => C / Real.log (n : ℝ) +
      (1 + 3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) / D)
      atTop (𝓝 (1 / D)) := by
    simpa only [mul_zero, add_zero, zero_add] using
      hc.add (((tendsto_const_nhds (x := (1 : ℝ))).add (hl.const_mul 3)).div_const D)
  filter_upwards [eventually_ge_atTop 3, hlog.eventually (eventually_gt_atTop 0),
    ht.eventually_le_const hd] with n hn hpos hn'
  refine (div_le_div_of_nonneg_right (h n hn) hpos.le).trans (le_trans (le_of_eq ?_) hn')
  unfold budget54
  field_simp

theorem combineLim54 {K : ℕ} (u R : Fin K → ℝ) (F : Fin K → ℕ → ℝ)
    (hu : ∀ a, 0 ≤ u a)
    (h : ∀ a, 0 < u a → ∀ d : ℝ, R a < d →
      ∀ᶠ n : ℕ in atTop, F a n / Real.log (n : ℝ) ≤ d) :
    ∀ d : ℝ, (∑ a : Fin K, u a * R a) < d →
      ∀ᶠ n : ℕ in atTop, (∑ a : Fin K, u a * F a n) / Real.log (n : ℝ) ≤ d := by
  intro d hd
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => ∑ a : Fin K, u a * (R a + ε))
      (𝓝[>] 0) (𝓝 (∑ a : Fin K, u a * R a)) := by
    refine tendsto_finsetSum _ ?_
    intro a _
    simpa only [add_zero] using ((tendsto_const_nhds (x := R a)).add he).const_mul (u a)
  have hepos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hcut⟩ := (hepos.and (ht.eventually_le_const hd)).exists
  have hpos : 0 < ε := hε
  · have hall : ∀ᶠ n : ℕ in atTop, ∀ a : Fin K,
        u a * (F a n / Real.log (n : ℝ)) ≤ u a * (R a + ε) := by
      refine Filter.eventually_all.mpr ?_
      intro a
      rcases (hu a).eq_or_lt with ha | ha
      · simp [← ha]
      · filter_upwards [h a ha (R a + ε) (lt_add_of_pos_right _ hpos)] with n hn
        exact mul_le_mul_of_nonneg_left hn (hu a)
    filter_upwards [hall] with n hn
    refine le_trans ?_ hcut
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun a _ => by rw [mul_div_assoc]; exact hn a


theorem klSelf54 (x : ℝ) : kl54 x x = 0 := by
  by_cases h0 : x = 0
  · simp [kl54, h0]
  by_cases h1 : 1-x = 0
  · simp [kl54, h1, div_self h0]
  simp [kl54, div_self h0, div_self h1]

-- If the optimal arm's index is below q, the (already observed)
-- optimal sample pays for the entire history up to this round.
-- Otherwise each pull past budget uses a different high sample mean.
theorem playBound54 {K : ℕ} (a b : Fin K) (X : Fin K → ℕ → ℝ) (A : ℕ → Fin K)
    (hX : ∀ a i, X a i ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (play : admissible54 n X A)
    {w r q v δ : ℝ} (hw : 0 < w) (hwr : w < r) (hrq : r < q) (hqv : q < v)
    (hv : v < 1) (hD : 0 < kl54 r q) (B : Finset ℝ)
    (cov : ∀ x : ℝ, 0 ≤ x → x ≤ q → ∃ p ∈ B, kl54 x q + δ ≤ tilt54 p v x)
    (hn : 3 ≤ n) :
    (cnt54 A a n : ℝ) ≤ ((K : ℝ) + 3 + budget54 n / kl54 r q) +
      (∑ s ∈ range n, pot54 B v δ (X b) s) +
      ∑ s ∈ range n, pot54 {r} w (kl54 r w) (X a) s := by
  refine path54 a b A (kl54 r q) hD (pot54 B v δ (X b))
    (pot54 {r} w (kl54 r w) (X a)) (potNonneg54 _ _ _ _) (potNonneg54 _ _ _ _) n ?_ hn
  intro j hjn hj hjK ha
  have hr := hw.trans hwr
  have hq := hr.trans hrq
  have hq1 := hqv.trans hv
  have ht : 3 ≤ j+1 := by omega
  obtain ⟨z, hz, hall⟩ := play.2 j hjn hjK ht
  rw [ha] at hz
  let x := empirical54 (X b) (cnt54 A b j)
  let y := empirical54 (X a) (cnt54 A a j)
  have hx : x ∈ Set.Icc (0:ℝ) 1 := empiricalMem54 _ (hX b) _
  have hy : y ∈ Set.Icc (0:ℝ) 1 := empiricalMem54 _ (hX a) _
  rcases lt_or_ge z q with hzq | hqz
  · left
    have hlog := budgetFloor54 ht
    have hbud : 0 ≤ budget54 (j+1) := (zero_le_one.trans (logLowerPath ht)).trans hlog
    have hxz : x ≤ z := by
      apply hall b x
      refine ⟨hx.1, hx.2, Or.inr rfl, ?_⟩
      change (cnt54 A b j : ℝ) * kl54 x x ≤ budget54 (j+1)
      rw [klSelf54, mul_zero]
      exact hbud
    have hbad : budget54 (j+1) < (cnt54 A b j : ℝ) * kl54 x q := by
      by_contra! he
      exact hzq.not_ge (hall b q ⟨hq.le, hq1.le, Or.inl ⟨hq, hq1⟩, he⟩)
    obtain ⟨p, hp, hpx⟩ := cov x hx.1 (hxz.trans hzq.le)
    apply le_trans _ (potDominates54 hp v δ (X b) (cnt54 A b j) (kl54 x q) hpx)
    have hcast : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
    have hpay := Real.exp_le_exp.mpr (hlog.trans hbad.le)
    rw [Real.exp_log hcast, Nat.cast_add, Nat.cast_one] at hpay
    exact hpay
  · right
    rcases le_or_gt y r with hyr | hry
    · left
      have hz1 : z < 1 := by
        rcases hz.2.2.1 with hz' | hyz
        · exact hz'.2
        · exact hyz.le.trans_lt (hyr.trans_lt (hrq.trans hq1))
      exact (mul_le_mul_of_nonneg_left (klMove54 hy.1 hyr hr hrq hqz hz1)
        (Nat.cast_nonneg _)).trans hz.2.2.2
    · right
      have hb : r ∈ ({r} : Finset ℝ) := Finset.mem_singleton_self _
      have hh : 0 + kl54 r w ≤ tilt54 r w y := by
        rw [zero_add]
        exact tiltUp54 hw hwr (hrq.trans hq1) hry.le
      simpa only [mul_zero, Real.exp_zero] using
        potDominates54 hb w (kl54 r w) (X a) (cnt54 A a j) 0 hh


theorem integrateArm54 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g h : Ω → ℝ) (x y z : ℝ) (mf : Integrable f P)
    (mg : Integrable g P) (mh : Integrable h P)
    (ig : (∫ ω, g ω ∂P) ≤ y) (ih : (∫ ω, h ω ∂P) ≤ z)
    (bound : ∀ ω, f ω ≤ x + g ω + h ω) :
    (∫ ω, f ω ∂P) ≤ x + y + z := by
  have mx : Integrable (fun _ : Ω => x) P := integrable_const _
  calc
    _ ≤ ∫ ω, x + g ω + h ω ∂P := integral_mono mf ((mx.add mg).add mh) bound
    _ = x + (∫ ω, g ω ∂P) + (∫ ω, h ω ∂P) := by
      have mxg : Integrable (fun ω => x + g ω) P := mx.add mg
      rw [integral_add mxg mh, integral_add mx mg, integral_const]
      simp
    _ ≤ _ := add_le_add (add_le_add le_rfl ig) ih

-- Sandwich the two means by fixed interior cutoffs. The slack left in
-- each exponential tilt pays for summing over all sample sizes.
theorem oneArm54 {K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin K → ℕ → Ω → ℝ)
    (A : ℕ → ℕ → Ω → Fin K) (μ : Fin K → ℝ) (a b : Fin K)
    (mx : ∀ a i, Measurable (X a i))
    (bx : ∀ a i ω, X a i ω ∈ Set.Icc (0 : ℝ) 1)
    (ex : ∀ a i, (∫ ω, X a i ω ∂P) = μ a)
    (mc : ∀ a n, Measurable (fun ω => cnt54 (fun j => A n j ω) a n))
    (hi : ∀ a, iIndepFun (X a) P)
    (play : ∀ n ω, admissible54 n (fun c i => X c i ω) (fun j => A n j ω))
    (hu : 0 ≤ μ a) (hab : μ a < μ b) (hb : μ b ≤ 1)
    (d : ℝ) (hd : rate54 (μ a) (μ b) < d) :
    ∀ᶠ n : ℕ in atTop, meanN54 P (A n) a n / Real.log (n : ℝ) ≤ d := by
  obtain ⟨r,q,hur,hrq,hqb,hD,hD'⟩ := approxRate54 hu hab hb
    (fun h => klPos54 hu (hab.trans_le hb) (hu.trans_lt hab) h hab.ne) hd
  obtain ⟨w,huw,hwr⟩ := exists_between hur
  obtain ⟨v,hqv,hvb⟩ := exists_between hqb
  have hw := hu.trans_lt huw
  have hr := hw.trans hwr
  have hq := hr.trans hrq
  have hv := hq.trans hqv
  have hv1 := hvb.trans_le hb
  have hq1 := hqv.trans hv1
  have hr1 := hrq.trans hq1
  have hw1 := hwr.trans hr1
  have hh := klPos54 hr.le hr1 hw hw1 hwr.ne'
  let δ := kl54 q v / 2
  have hδ : 0 < δ := half_pos (klPos54 hq.le hq1 hv hv1 hqv.ne)
  obtain ⟨B,hB,cov⟩ := cover54 hq hqv hv1 hδ (by
    intro x hx hxq
    unfold δ
    linarith only [klGap54 hx hxq hq hqv hv1])
  obtain ⟨C,lo⟩ := potSumIntegral54 P (X b) (mx b) (hi b) B v δ hδ (by
    intro p hp i
    obtain ⟨hp0,hpv⟩ := hB p hp
    exact tiltIntegral54 P (X b i) (mx b i) (bx b i) hp0 (hpv.trans hv1) hv hv1
      (.inl ⟨hpv.le, (ex b i).symm ▸ hvb.le⟩))
  obtain ⟨E,up⟩ := potSumIntegral54 P (X a) (mx a) (hi a) {r} w (kl54 r w) hh (by
    intro p hp i
    obtain rfl := Finset.mem_singleton.mp hp
    exact tiltIntegral54 P (X a i) (mx a i) (bx a i) hr hr1 hw hw1
      (.inr ⟨hwr.le, (ex a i).symm ▸ huw.le⟩))
  refine afterBudget54 _ _ ((K : ℝ) + 3 + C + E) d hD hD' ?_
  intro n hn
  rw [show (K : ℝ) + 3 + C + E + budget54 n / kl54 r q =
    (K : ℝ) + 3 + budget54 n / kl54 r q + C + E by ring]
  exact integrateArm54 P _ _ _ _ _ _ (cntInt54 P (A n) a n (mc a n))
    (lo n).1 (up n).1 (lo n).2 (up n).2
    (fun ω => playBound54 a b (fun c i => X c i ω) (fun j => A n j ω)
      (fun c i => bx c i ω) (play n ω) hw hwr hrq hqv hv1 hD B cov hn)


theorem prove_claim_1 : claim_1 := by
  intro K Ω S mΩ mS P prob U X A μ b mu mx bx ex joint hist play best
  have hp := fun n => noPeekOfHistory54 U X (A n) (hist n)
  have mc := fun n => cntMeasFresh54 U X (A n) mu mx (hp n)
  have hi := armIndepFresh54 P U X joint
  have fresh := fun n => freshOfNoPeek54 P U X (A n) mu mx joint (hp n)
  have hb : μ b ≤ 1 := by
    rw [← ex b 0]
    have ix : Integrable (X b 0) P := by
      refine Integrable.of_bound (mx b 0).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (bx b 0 ω).1]
      exact (bx b 0 ω).2
    have hh := integral_mono ix (integrable_const (1 : ℝ)) (fun ω => (bx b 0 ω).2)
    simpa using hh
  have hu (a : Fin K) : 0 ≤ μ a := by
    rw [← ex a 0]
    exact integral_nonneg fun ω => (bx a 0 ω).1
  have heq (n : ℕ) := regretEq54 P X (A n) μ b mx bx ex (mc n) (fresh n) n
  simp_rw [heq]
  intro d hd
  refine combineLim54 (fun a => μ b - μ a) (fun a => rate54 (μ a) (μ b))
    (fun a n => meanN54 P (A n) a n) (fun a => sub_nonneg.mpr (best a)) ?_ d ?_
  · intro a ha d hd
    exact oneArm54 P X A μ a b mx bx ex (fun c n => mc n c n) hi play
      (hu a) (sub_pos.mp ha) hb d hd
  · refine lt_of_eq_of_lt ?_ hd
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split
    · rfl
    · rename_i h
      rw [le_antisymm (best a) (not_lt.mp h), sub_self, zero_mul]

end Audit.A10677
