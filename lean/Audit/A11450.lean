import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11450

open MeasureTheory

-- [REPAIR] IMPLICIT_GUARD: Events must be measurable on general output spaces. On discrete outputs every subset is measurable.
def DPEvents {Ω : Type} [MeasurableSpace Ω] (ε d : ℝ) (P Q : Measure Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet s → P.real s ≤ Real.exp ε * Q.real s + d

-- A pair records probabilities of one common final test in two adjacent worlds.
-- Continuations may depend on every realized value, even off the support.
-- A public coin (including the analyst's seed) consumes no private round.
inductive DPPair (ε d : ℝ) : ℕ → ℝ → ℝ → Prop where
  | leaf (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) : DPPair ε d 0 x x
  | coin {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v)
      (tail : ∀ x, DPPair ε d n (u x) (v x)) :
      DPPair ε d n (∫ x, u x ∂P) (∫ x, v x ∂P)
  | step {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
      (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (pq : DPEvents ε d P Q) (qp : DPEvents ε d Q P)
      (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v)
      (tail : ∀ x, DPPair ε d n (u x) (v x)) :
      DPPair ε d (n+1) (∫ x, u x ∂P) (∫ x, v x ∂Q)

-- Matrices with m rows are functions on Fin m with values in an arbitrary row type.
def DPadj {α : Type} {m : ℕ} (a b : Fin m → α) : Prop :=
  ∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j

-- The algorithm supplies a probability law at every input.
def DPMechanism {α Ω : Type} {m : ℕ} [MeasurableSpace Ω] (ε d : ℝ)
    (M : (Fin m → α) → Measure Ω) : Prop :=
  (∀ a, IsProbabilityMeasure (M a)) ∧
  ∀ a b, DPadj a b → DPEvents ε d (M a) (M b)

-- Event semantics for an adaptive experiment. At a fixed history both worlds use
-- the same M, on different databases. Each continuation is chosen after x.
-- The terminal x is the chance of the event given the entire public history,
-- common to both worlds (a fixed event has terminal values 0 and 1).
-- [REPAIR] IMPLICIT_GUARD: At each history the two continuation probabilities must be measurable functions of the observed output so both integrals are well defined.
-- [REPAIR] SAFE_GENERALIZATION: Shared terminal probabilities in [0,1] also allow randomized tests, retaining every event indicator.
-- [REPAIR] SAFE_GENERALIZATION: Public coins, including the analyst's seed, may be sampled at any depth without consuming a private round.
inductive DPGame (ε d : ℝ) : ℕ → ℝ → ℝ → Prop where
  | terminal (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) : DPGame ε d 0 x x
  | sample {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v)
      (next : ∀ x, DPGame ε d n (u x) (v x)) :
      DPGame ε d n (∫ x, u x ∂P) (∫ x, v x ∂P)
  | query {n m : ℕ} {α Ω : Type} [MeasurableSpace Ω]
      (M : (Fin m → α) → Measure Ω) (privateM : DPMechanism ε d M)
      (a b : Fin m → α) (adj : DPadj a b)
      (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v)
      (next : ∀ x, DPGame ε d n (u x) (v x)) :
      DPGame ε d (n+1) (∫ x, u x ∂M a) (∫ x, v x ∂M b)

-- [REPAIR] IMPLICIT_GUARD: Evaluate the Theorem 1.1 budget only with proofs of 0 < δ ≤ 1. At zero 1/δ is undefined. Above one the radicand is negative for positive k.
noncomputable def DPBudget (n : ℕ) (ε δ : ℝ) (_pos : 0 < δ) (_small : δ ≤ 1) : ℝ :=
  Real.sqrt (2 * (n : ℝ) * Real.log (1 / δ)) * ε +
    (n : ℝ) * ε * (Real.exp ε - 1) / 2

-- [REPAIR] SAFE_GENERALIZATION: For δ > 1, k*d+δ alone covers every event at any finite budget. This includes the defined case k = 0.
-- [REPAIR] IMPLICIT_GUARD: At δ = 0 give the whole right-hand family for arbitrarily small positive slack η, including η in the failure term. No finite limit is asserted.
-- [REPAIR] SAFE_GENERALIZATION: The final conjunct is an additional basic composition guarantee covering k = 0 and ε = 0 too. It assigns no value to the printed formula.
def claim_1 : Prop :=
  ∀ (ε δ d : ℝ), 0 ≤ ε → 0 ≤ δ → 0 ≤ d →
    ∀ (k : ℕ) (p q : ℝ), DPGame ε d k p q →
      (∀ (hδ : 0 < δ) (hδ1 : δ ≤ 1),
        p ≤ Real.exp (DPBudget k ε δ hδ hδ1) * q + ((k : ℝ) * d + δ) ∧
        q ≤ Real.exp (DPBudget k ε δ hδ hδ1) * p + ((k : ℝ) * d + δ)) ∧
      (1 < δ → ∀ B : ℝ,
        p ≤ Real.exp B * q + ((k : ℝ) * d + δ) ∧
        q ≤ Real.exp B * p + ((k : ℝ) * d + δ)) ∧
      (δ = 0 →
        (∀ (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1),
          p ≤ Real.exp (DPBudget k ε η hη hη1) * q + ((k : ℝ) * d + η) ∧
          q ≤ Real.exp (DPBudget k ε η hη hη1) * p + ((k : ℝ) * d + η)) ∧
        (p ≤ Real.exp ((k : ℝ) * ε) * q + (k : ℝ) * d ∧
         q ≤ Real.exp ((k : ℝ) * ε) * p + (k : ℝ) * d))

theorem dp_from_game {ε d p q : ℝ} {k : ℕ} (h : DPGame ε d k p q) :
    DPPair ε d k p q := by
  induction h with
  | terminal x hx => exact .leaf x hx
  | sample P u v hu hv _ ih => exact .coin P u v hu hv ih
  | query M hM a b adj u v hu hv _ ih =>
      have reverse : DPadj b a := by
        obtain ⟨i, hi, he⟩ := adj
        exact ⟨i, hi.symm, fun j hj => (he j hj).symm⟩
      let probA : IsProbabilityMeasure (M a) := hM.1 a
      let probB : IsProbabilityMeasure (M b) := hM.1 b
      exact .step (M a) (M b) (hM.2 a b adj) (hM.2 b a reverse) u v hu hv ih

theorem dp_unit_int {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {u : Ω → ℝ} (hu : Measurable u)
    (bu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) : Integrable u P :=
  Integrable.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (bu x).1]
    exact (bu x).2)

theorem dp_unit_mean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {u : Ω → ℝ} (hu : Measurable u)
    (bu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) : 0 ≤ (∫ x, u x ∂P) ∧ (∫ x, u x ∂P) ≤ 1 := by
  refine ⟨integral_nonneg (fun x => (bu x).1), ?_⟩
  simpa using integral_mono (dp_unit_int P hu bu) (integrable_const (1 : ℝ))
    (fun x => (bu x).2)

theorem dp_bounds {ε d p q : ℝ} {n : ℕ} (h : DPPair ε d n p q) :
    (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) := by
  induction h with
  | leaf _ hx => exact ⟨hx,hx⟩
  | coin P u v hu hv _ ih =>
      exact ⟨dp_unit_mean P hu (fun x => (ih x).1), dp_unit_mean P hv (fun x => (ih x).2)⟩
  | step P Q _ _ u v hu hv _ ih =>
      exact ⟨dp_unit_mean P hu (fun x => (ih x).1), dp_unit_mean Q hv (fun x => (ih x).2)⟩

theorem dp_swap {ε d p q : ℝ} {n : ℕ} (h : DPPair ε d n p q) :
    DPPair ε d n q p := by
  induction h with
  | leaf x hx => exact .leaf x hx
  | coin P u v hu hv _ ih => exact .coin P v u hv hu ih
  | step P Q pq qp u v hu hv _ ih => exact .step Q P qp pq v u hv hu ih

theorem dp_average {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v)
    (bu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (bv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (t c : ℝ) (h : ∀ x, u x ≤ t * v x + c) :
    (∫ x, u x ∂P) ≤ t * (∫ x, v x ∂P) + c := by
  have hv' := (dp_unit_int P hv bv).const_mul t
  have h' := integral_mono (dp_unit_int P hu bu) (hv'.add (integrable_const c)) h
  simpa [integral_add hv' (integrable_const c), integral_const_mul] using h'

theorem dp_lift {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (he : ∀ s : Set Ω, MeasurableSet s → P.real s ≤ r * Q.real s + d)
    (g : Ω → ℝ) (hg : Measurable g) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ L) :
    (∫ x, g x ∂P) ≤ r * (∫ x, g x ∂Q) + d * L := by
  have layer (μ : Measure Ω) [IsProbabilityMeasure μ] :
      (∫ x, g x ∂μ) = ∫ t in Set.Ioc 0 L, μ.real {x | t ≤ g x} := by
    have hi : Integrable g μ := by
      refine Integrable.of_bound hg.aestronglyMeasurable L (ae_of_all μ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
      exact (hb x).2
    exact hi.integral_eq_integral_Ioc_meas_le (ae_of_all μ fun x => (hb x).1)
      (ae_of_all μ fun x => (hb x).2)
  have hq : Antitone (fun t : ℝ => Q.real {x | t ≤ g x}) :=
    fun _ _ h => measureReal_mono (fun _ hx => h.trans hx)
  have hi : IntegrableOn (fun t : ℝ => r * Q.real {x | t ≤ g x}) (Set.Ioc 0 L) := by
    refine Integrable.of_bound (measurable_const.mul hq.measurable).aestronglyMeasurable
      r (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr measureReal_nonneg)]
    exact mul_le_of_le_one_right hr measureReal_le_one
  have hc : IntegrableOn (fun _ : ℝ => d) (Set.Ioc 0 L) := by
    refine Integrable.of_bound measurable_const.aestronglyMeasurable d (ae_of_all _ fun _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg hd]
  rw [layer P, layer Q]
  calc
    _ ≤ ∫ t in Set.Ioc 0 L, (r * Q.real {x | t ≤ g x} + d) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
        (hi.add hc) (ae_of_all _ fun t => ?_)
      exact he _ (measurableSet_le measurable_const hg)
    _ = _ := by
      rw [integral_add hi hc, integral_const_mul, setIntegral_const,
        Real.volume_real_Ioc_of_le hL, sub_zero, smul_eq_mul, mul_comm L d]

theorem dp_bridge (r t a b : ℝ) (hr : 1 < r) (hab : b ≤ a) (hb : 0 ≤ b) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ ∀ u v : ℝ, u ≤ 1 →
      u - t / r * v ≤ a → u - t * r * v ≤ b →
      w + r * max (u - w) 0 - max (w - u) 0 / r ≤ t * v + (r*a+b)/(r+1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrp : 0 < r + 1 := add_pos hr0 zero_lt_one
  have hrm : 0 < r - 1 := sub_pos.mpr hr
  let z := (r*a+b)/(r+1)
  have hz : z * (r + 1) = r*a+b := div_mul_cancel₀ _ hrp.ne'
  have hza : z ≤ a := by
    apply (div_le_iff₀ hrp).mpr
    linarith only [hab]
  let h := (r*a-z)/(r-1)
  have hh : h * (r - 1) = r*a-z := div_mul_cancel₀ _ hrm.ne'
  have hh0 : 0 ≤ h := by
    apply div_nonneg _ hrm.le
    linarith only [hza, mul_nonneg hrm.le (hb.trans hab)]
  refine ⟨min h 1, le_min hh0 zero_le_one, min_le_right _ _, ?_⟩
  intro u v hu ha hb'
  rcases le_or_gt u (min h 1) with hul | hug
  · rw [max_eq_right (sub_nonpos.mpr hul), max_eq_left (sub_nonneg.mpr hul),
      mul_zero, add_zero, sub_le_comm, le_div_iff₀ hr0]
    linarith only [hb', hz, hh, mul_le_mul_of_nonneg_right (min_le_left h 1) hrm.le]
  · have hhu : h ≤ u := le_of_not_gt fun hlt ↦
      hug.not_ge (le_min hlt.le hu)
    rw [min_eq_left (hhu.trans hu), max_eq_left (sub_nonneg.mpr hhu),
      max_eq_right (sub_nonpos.mpr hhu), zero_div, sub_zero]
    have hmul := mul_le_mul_of_nonneg_left ha hr0.le
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ t hr0.ne'] at hmul
    linarith only [hh, hmul]

theorem dpi_bounded {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} {L : ℝ}
    (hf : Measurable f) (bf : ∀ x, 0 ≤ f x ∧ f x ≤ L) : Integrable f P := by
  refine (integrable_const L).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bf x).1]
  exact (bf x).2

theorem dp_interp {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (r d t c w : ℝ) (hr : 1 < r) (hd : 0 ≤ d) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v)
    (bu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (bv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (fw : ∀ g : Ω → ℝ, Measurable g → ∀ L : ℝ, 0 ≤ L → (∀ x, 0 ≤ g x ∧ g x ≤ L) →
      (∫ x, g x ∂P) ≤ r * (∫ x, g x ∂Q) + d * L)
    (bw : ∀ g : Ω → ℝ, Measurable g → ∀ L : ℝ, 0 ≤ L → (∀ x, 0 ≤ g x ∧ g x ≤ L) →
      (∫ x, g x ∂Q) ≤ r * (∫ x, g x ∂P) + d * L)
    (h : ∀ x, w + r * max (u x - w) 0 - max (w - u x) 0 / r ≤ t * v x + c) :
    (∫ x, u x ∂P) - t * (∫ x, v x ∂Q) ≤ d + c := by
  let a := fun x => max (u x - w) 0
  let b := fun x => max (w - u x) 0
  have ma : Measurable a := (hu.sub measurable_const).max measurable_const
  have mb : Measurable b := (measurable_const.sub hu).max measurable_const
  have ba : ∀ x, 0 ≤ a x ∧ a x ≤ 1 - w := fun x =>
    ⟨le_max_right _ _, max_le (sub_le_sub (bu x).2 (le_refl w)) (sub_nonneg.mpr hw')⟩
  have bb : ∀ x, 0 ≤ b x ∧ b x ≤ w := fun x =>
    ⟨le_max_right _ _, max_le (sub_le_self _ (bu x).1) hw⟩
  have up : (∫ x, u x ∂P) = w + (∫ x, a x ∂P) - (∫ x, b x ∂P) := by
    have decomp : u = fun x => w + a x - b x := by
      funext x
      dsimp [a, b]
      rcases le_total (u x) w with hx | hx
      · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
        linarith
      · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
        linarith
    have ia := dpi_bounded P ma ba
    have ib := dpi_bounded P mb bb
    have iwa : Integrable (fun x => w + a x) P := (integrable_const w).add ia
    rw [decomp, integral_sub iwa ib,
      integral_add (integrable_const w) ia, integral_const, probReal_univ, one_smul]
  have bound : w + r * (∫ x, a x ∂Q) - (∫ x, b x ∂Q) / r ≤ t * (∫ x, v x ∂Q) + c := by
    have ia := (dpi_bounded Q ma ba).const_mul r
    have ib := (dpi_bounded Q mb bb).div_const r
    have iv := (dpi_bounded Q hv bv).const_mul t
    have iwa : Integrable (fun x => w + r * a x) Q := (integrable_const w).add ia
    have hi : (∫ x, w + r * a x - b x / r ∂Q) ≤ ∫ x, t * v x + c ∂Q :=
      integral_mono (iwa.sub ib) (iv.add (integrable_const c)) h
    rw [integral_sub iwa ib, integral_add (integrable_const w) ia,
      integral_add iv (integrable_const c), integral_const, integral_const,
      probReal_univ, one_smul, one_smul, integral_const_mul, integral_div, integral_const_mul] at hi
    exact hi
  have back : (∫ x, b x ∂Q) / r ≤ (∫ x, b x ∂P) + d * w := by
    apply (div_le_iff₀ (zero_lt_one.trans hr)).mpr
    linarith only [bw b mb w hw bb, mul_le_mul_of_nonneg_left hr.le (mul_nonneg hd hw)]
  linarith only [up, bound, back, fw a ma (1 - w) (sub_nonneg.mpr hw') ba]

lemma dpm_sinh_le (z : ℝ) (hz : 0 ≤ z) : Real.sinh z ≤ Real.cosh z * z := by
  refine hasSum_le (fun n => ?_) (Real.hasSum_sinh z) ((Real.hasSum_cosh z).mul_right z)
  rw [pow_succ, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * n))

theorem dp_moment (r z : ℝ) (hr : 1 ≤ r) (hz : 0 ≤ z) :
    (r * Real.exp z + Real.exp (-z))/(r+1) ≤ Real.exp (z*(r-1)/2+z^2/2) := by
  have hd : 0 < r + 1 := by linarith
  have hm : 0 ≤ r - 1 := sub_nonneg.mpr hr
  have hc := (Real.cosh_pos z).le
  have ht : (r - 1) / (r + 1) ≤ (r - 1) / 2 :=
    div_le_div_of_nonneg_left hm (by norm_num) (by linarith)
  calc
    _ = Real.cosh z + (r - 1) / (r + 1) * Real.sinh z := by
      rw [Real.cosh_eq, Real.sinh_eq]
      field_simp
      ring
    _ ≤ Real.cosh z + (r - 1) / (r + 1) * (Real.cosh z * z) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (dpm_sinh_le z hz)
        (div_nonneg hm hd.le)) _
    _ ≤ Real.cosh z + (r - 1) / 2 * (Real.cosh z * z) :=
      add_le_add_right (mul_le_mul_of_nonneg_right ht (mul_nonneg hc hz)) _
    _ = (z * (r - 1) / 2 + 1) * Real.cosh z := by ring
    _ ≤ Real.exp (z * (r - 1) / 2) * Real.exp (z ^ 2 / 2) :=
      mul_le_mul (Real.add_one_le_exp _) (Real.cosh_le_exp_half_sq z) hc (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem dp_optimize (k ε δ : ℝ) (hk : 0 < k) (hε : 0 < ε) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∃ l : ℝ, 0 ≤ l ∧ Real.exp (-l * (Real.sqrt (2*k*Real.log (1/δ)) * ε +
      k*ε*(Real.exp ε-1)/2) + k * (l*ε*(Real.exp ε-1)/2 + (l*ε)^2/2)) = δ := by
  let t := Real.sqrt (2*k*Real.log (1/δ))
  have ht : t^2 = 2*k*Real.log (1/δ) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hk.le)
      (Real.log_nonneg ((one_le_div hd).mpr hd1)))
  let l := t / (k*ε)
  have hke := mul_pos hk hε
  have hl : l * (k*ε) = t := div_mul_cancel₀ _ hke.ne'
  refine ⟨l, div_nonneg (Real.sqrt_nonneg _) hke.le, ?_⟩
  have he : -l * (t * ε + k*ε*(Real.exp ε-1)/2) +
      k * (l*ε*(Real.exp ε-1)/2 + (l*ε)^2/2) = -Real.log (1/δ) := by
    apply mul_left_cancel₀ hk.ne'
    calc
      _ = (l * (k*ε) - t)^2 / 2 - t^2 / 2 := by ring
      _ = k * -Real.log (1/δ) := by rw [hl, sub_self, ht]; ring
  rw [he, one_div, Real.log_inv, neg_neg, Real.exp_log hd]

theorem dp_basic_step {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε d a b : ℝ)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (pq : DPEvents ε d P Q)
    (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v)
    (bu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (bv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (h : ∀ x, u x ≤ a * v x + b) :
    (∫ x, u x ∂P) ≤ Real.exp ε * a * (∫ x, v x ∂Q) + (b + d) := by
  let w := fun x => max (u x - b) 0
  have mw : Measurable w := (hu.sub measurable_const).max measurable_const
  have bw : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le ((sub_le_self _ hb).trans (bu x).2) zero_le_one⟩
  have left := dp_average P u w hu mw bu bw 1 b (fun x => by
    rw [one_mul]
    exact sub_le_iff_le_add.mp (le_max_left _ _))
  have mid := dp_lift P Q (Real.exp ε) d (Real.exp_pos ε).le hd pq w mw 1 zero_le_one bw
  have right := dp_average Q w v mw hv bw bv a 0 (fun x => by
    rw [add_zero]
    exact max_le (sub_le_iff_le_add.mpr (h x)) (mul_nonneg ha (bv x).1))
  linarith only [left, mid, mul_le_mul_of_nonneg_left right (Real.exp_pos ε).le]

theorem dp_basic {ε d p q : ℝ} {n : ℕ} (hd : 0 ≤ d) (h : DPPair ε d n p q) :
    p ≤ Real.exp ((n : ℝ) * ε) * q + (n : ℝ) * d := by
  induction h with
  | leaf _ _ => simp
  | @coin n Ω _ P _ u v hu hv tail ih =>
      exact dp_average P u v hu hv (fun x => (dp_bounds (tail x)).1)
        (fun x => (dp_bounds (tail x)).2) _ _ ih
  | @step n Ω _ P Q _ _ pq _ u v hu hv tail ih =>
      have ans := dp_basic_step P Q ε d (Real.exp ((n : ℝ) * ε)) (n * d)
        hd (Real.exp_pos _).le (by positivity) pq u v hu hv
        (fun x => (dp_bounds (tail x)).1) (fun x => (dp_bounds (tail x)).2) ih
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, add_mul, one_mul,
        mul_comm (Real.exp ((n : ℝ) * ε))]
      exact ans

noncomputable def dp_cost (ε l : ℝ) : ℝ :=
  l * ε * (Real.exp ε - 1) / 2 + (l * ε)^2 / 2

noncomputable def dp_tail (d ε l : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  n * d + Real.exp (-l * s + n * dp_cost ε l)

theorem dp_recur (d ε l s : ℝ) (n : ℕ) (he : 0 < ε) (hl : 0 ≤ l) :
    d + (Real.exp ε * dp_tail d ε l n (s - ε) + dp_tail d ε l n (s + ε)) /
      (Real.exp ε + 1) ≤ dp_tail d ε l (n + 1) s := by
  let z := -l * s + n * dp_cost ε l
  have r : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr he
  have H := dp_moment (Real.exp ε) (l*ε) r.le (mul_nonneg hl he.le)
  have hM := mul_le_mul_of_nonneg_left H (Real.exp_pos z).le
  have hm : dp_tail d ε l n (s - ε) = n*d + Real.exp z * Real.exp (l*ε) := by
    unfold dp_tail
    rw [← Real.exp_add]
    congr 2
    dsimp [z]
    ring
  have hp : dp_tail d ε l n (s + ε) = n*d + Real.exp z * Real.exp (-(l*ε)) := by
    unfold dp_tail
    rw [← Real.exp_add]
    congr 2
    dsimp [z]
    ring
  have hn : dp_tail d ε l (n+1) s =
      n*d + d + Real.exp z * Real.exp (dp_cost ε l) := by
    unfold dp_tail
    rw [← Real.exp_add, Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, ← add_assoc]
  rw [hm, hp, hn]
  refine le_trans ?_ (add_le_add_right hM ((n : ℝ) * d + d))
  have nonzero : Real.exp ε + 1 ≠ 0 := by positivity
  apply le_of_eq
  field_simp
  ring

theorem dp_mgf {ε d p q : ℝ} {n : ℕ} (he : 0 < ε) (hd : 0 ≤ d)
    (l : ℝ) (hl : 0 ≤ l) (h : DPPair ε d n p q) (s : ℝ) :
    p - Real.exp s * q ≤ dp_tail d ε l n s := by
  induction h generalizing s with
  | leaf x hx =>
      simp only [dp_tail, Nat.cast_zero, zero_mul, zero_add, add_zero]
      rcases le_total 0 s with h0 | h0
      · have aux := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr h0) hx.1
        linarith only [aux,Real.exp_pos (-l*s)]
      · have aux := Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.mpr hl) h0)
        linarith only [aux, hx.2, mul_nonneg (Real.exp_pos s).le hx.1]
  | @coin n Ω _ P _ u v hu hv tail ih =>
      have aux := dp_average P u v hu hv (fun x => (dp_bounds (tail x)).1)
        (fun x => (dp_bounds (tail x)).2) (Real.exp s) (dp_tail d ε l n s)
        (fun x => by linarith only [ih x s])
      linarith only [aux]
  | @step n Ω _ P Q _ _ pq qp u v hu hv tail ih =>
      let a := dp_tail d ε l n (s - ε)
      let b := dp_tail d ε l n (s + ε)
      have r : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr he
      have hab : b ≤ a := by
        unfold b a dp_tail
        exact add_le_add_right (Real.exp_le_exp.mpr (add_le_add_left
          (mul_le_mul_of_nonpos_left (by linarith only [he]) (neg_nonpos.mpr hl)) _)) _
      have hb : 0 ≤ b := by unfold b dp_tail; positivity
      obtain ⟨w, hw, hw', cert⟩ := dp_bridge (Real.exp ε) (Real.exp s) a b r hab hb
      refine le_trans ?_ (dp_recur d ε l s n he hl)
      refine dp_interp P Q (Real.exp ε) d (Real.exp s) _ w r hd hw hw' u v hu hv
        (fun x => (dp_bounds (tail x)).1) (fun x => (dp_bounds (tail x)).2)
        (dp_lift P Q _ _ (Real.exp_pos ε).le hd pq)
        (dp_lift Q P _ _ (Real.exp_pos ε).le hd qp) ?_
      intro x
      apply cert (u x) (v x) (dp_bounds (tail x)).1.2
      · simpa only [Real.exp_sub] using ih x (s - ε)
      · simpa only [Real.exp_add] using ih x (s + ε)

theorem dp_oneway {ε δ d p q : ℝ} {k : ℕ}
    (he : 0 ≤ ε) (hpos : 0 < δ) (hsmall : δ ≤ 1) (hd' : 0 ≤ d)
    (h : DPPair ε d k p q) :
    p ≤ Real.exp (DPBudget k ε δ hpos hsmall) * q + ((k : ℝ)*d + δ) := by
  have hd := hpos.le
  have aux := dp_basic hd' h
  unfold DPBudget
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero,
      Real.sqrt_zero, zero_div, Real.exp_zero, one_mul] at aux ⊢
    exact aux.trans (le_add_of_nonneg_right hd)
  rcases he.eq_or_lt with hzero | hε
  · subst ε
    simp only [mul_zero, zero_mul, zero_add, zero_div, Real.exp_zero, one_mul] at aux ⊢
    exact aux.trans (by linarith only [hd])
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  obtain ⟨l, hl, opt⟩ := dp_optimize k ε δ hk' hε hpos hsmall
  have bound := dp_mgf hε hd' l hl h
    (Real.sqrt (2 * (k : ℝ) * Real.log (1 / δ)) * ε + k * ε * (Real.exp ε - 1) / 2)
  unfold dp_tail dp_cost at bound
  rw [opt] at bound
  exact (sub_le_iff_le_add.mp bound).trans_eq (add_comm _ _)

theorem dp_vacuous {ε δ d p q : ℝ} {k : ℕ}
    (hbig : 1 < δ) (hd' : 0 ≤ d) (h : DPPair ε d k p q) (B : ℝ) :
    p ≤ Real.exp B * q + ((k : ℝ) * d + δ) := by
  have hq := mul_nonneg (Real.exp_pos B).le (dp_bounds h).2.1
  have ha : 0 ≤ (k : ℝ) * d := by positivity
  linarith only [hq, ha, (dp_bounds h).1.2, hbig]

theorem prove_claim_1 : claim_1 := by
  intro ε δ d he _hd hd' k p q play
  have h := dp_from_game play
  have rev := dp_swap h
  refine ⟨?_, ?_, ?_⟩
  · intro hδ hδ1
    exact ⟨dp_oneway he hδ hδ1 hd' h, dp_oneway he hδ hδ1 hd' rev⟩
  · intro hbig B
    exact ⟨dp_vacuous hbig hd' h B, dp_vacuous hbig hd' rev B⟩
  · intro _hzero
    refine ⟨?_, dp_basic hd' h, dp_basic hd' rev⟩
    intro η hη hη1
    exact ⟨dp_oneway he hη hη1 hd' h, dp_oneway he hη hη1 hd' rev⟩

end Audit.A11450
