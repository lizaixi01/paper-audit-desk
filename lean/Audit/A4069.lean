import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4069

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S A : Type} [MeasurableSpace S] [MeasurableSpace A]

structure ProcessLaw (S A : Type) [MeasurableSpace S] [MeasurableSpace A] where
  initial : Measure S
  init_prob : IsProbabilityMeasure initial
  move : ℕ → Kernel (S × A) S
  markov : ∀ t, IsMarkovKernel (move t)

structure Decision (S A : Type) [MeasurableSpace S] [MeasurableSpace A] where
  act : ℕ → Kernel S A
  markov : ∀ t, IsMarkovKernel (act t)

noncomputable def states (M : ProcessLaw S A) (p : Decision S A) : ℕ → Measure S
  | 0 => M.initial
  | t+1 => M.move t ∘ₘ (states M p t ⊗ₘ p.act t)

theorem states_prob (M : ProcessLaw S A) (p : Decision S A) (t : ℕ) :
    IsProbabilityMeasure (states M p t) := by
  induction t with
  | zero => exact M.init_prob
  | succ t ih =>
    let : IsMarkovKernel (M.move t) := M.markov t
    let : IsMarkovKernel (p.act t) := p.markov t
    rw [states]
    infer_instance

def Boxed (f : S → ℝ) (B : ℝ) : Prop :=
  StronglyMeasurable f ∧ ∀ s, 0 ≤ f s ∧ f s ≤ B

theorem Boxed.int {f : S → ℝ} {B : ℝ} (b : Boxed f B) (μ : Measure S)
    [IsFiniteMeasure μ] : Integrable f μ := by
  apply Integrable.of_bound b.1.aestronglyMeasurable B
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (b.2 s).1]
    exact (b.2 s).2

theorem Boxed.mean {f : S → ℝ} {B : ℝ} (b : Boxed f B) (μ : Measure S)
    [IsProbabilityMeasure μ] : 0 ≤ ∫ s, f s ∂μ ∧ (∫ s, f s ∂μ) ≤ B := by
  refine ⟨integral_nonneg (fun s => (b.2 s).1), ?_⟩
  calc
    _ ≤ ∫ _s, B ∂μ := integral_mono (b.int μ) (integrable_const _) (fun s => (b.2 s).2)
    _ = B := by simp

noncomputable def observe (p : Decision S A) (t : ℕ) (g : S × A → ℝ) (s : S) : ℝ :=
  ∫ a, g (s,a) ∂p.act t s

noncomputable def future (M : ProcessLaw S A) (t : ℕ) (f : S → ℝ) (z : S × A) : ℝ :=
  ∫ s, f s ∂M.move t z

theorem Boxed.slice {g : S × A → ℝ} {B : ℝ} (b : Boxed g B) (s : S) :
    Boxed (fun a => g (s,a)) B :=
  ⟨b.1.comp_measurable (measurable_const.prodMk measurable_id), fun a => b.2 (s,a)⟩

theorem Boxed.obs {g : S × A → ℝ} {B : ℝ} (b : Boxed g B) (p : Decision S A) (t : ℕ) :
    Boxed (observe p t g) B := by
  let : IsMarkovKernel (p.act t) := p.markov t
  exact ⟨b.1.integral_kernel_prod_right', fun s => (b.slice s).mean _⟩

theorem Boxed.next {f : S → ℝ} {B : ℝ} (b : Boxed f B) (M : ProcessLaw S A) (t : ℕ) :
    Boxed (future M t f) B := by
  let : IsMarkovKernel (M.move t) := M.markov t
  exact ⟨b.1.integral_kernel, fun z => b.mean _⟩

theorem stepMean (M : ProcessLaw S A) (p : Decision S A) (t : ℕ)
    {f : S → ℝ} {B : ℝ} (b : Boxed f B) :
    (∫ s, f s ∂states M p (t+1)) =
    ∫ s, observe p t (future M t f) s ∂states M p t := by
  let : IsMarkovKernel (p.act t) := p.markov t
  let : IsMarkovKernel (M.move t) := M.markov t
  let : IsProbabilityMeasure (states M p t) := states_prob M p t
  let μ := states M p t ⊗ₘ p.act t
  have h : Integrable f (M.move t ∘ₘ μ) := b.int _
  rw [Measure.comp_eq_comp_const_apply] at h
  have e := Kernel.integral_comp h
  rw [← Measure.comp_eq_comp_const_apply, Kernel.const_apply] at e
  exact e.trans (Measure.integral_compProd ((b.next M t).int μ))

noncomputable def average (T : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T, x t) / T

noncomputable def risk (M : ProcessLaw S A) (T : ℕ) (p : Decision S A)
    (loss : ℕ → S → ℝ) : ℝ :=
  average T fun t => ∫ s, loss t s ∂states M p t

noncomputable def bill (M : ProcessLaw S A) (C : S × A → ℝ) (T : ℕ)
    (p : Decision S A) : ℝ :=
  ∑ t ∈ Finset.range T, ∫ s, observe p t C s ∂states M p t

noncomputable def value (M : ProcessLaw S A) (C : S × A → ℝ) (p : Decision S A) :
    ℕ → ℕ → S → ℝ
  | 0, _ => fun _ => 0
  | n+1, t => observe p t (C + future M t (value M C p n (t+1)))

noncomputable def actionValue (M : ProcessLaw S A) (C : S × A → ℝ)
    (p : Decision S A) (T t : ℕ) : S × A → ℝ :=
  C + future M t (value M C p (T - (t+1)) (t+1))

theorem Boxed.plus {f g : S → ℝ} {L B : ℝ} (hf : Boxed f L) (hg : Boxed g B) :
    Boxed (f+g) (L+B) :=
  ⟨hf.1.add hg.1, fun s => ⟨add_nonneg (hf.2 s).1 (hg.2 s).1,
    add_le_add (hf.2 s).2 (hg.2 s).2⟩⟩

theorem valueBounds (M : ProcessLaw S A) {C : S × A → ℝ} (hc : Boxed C 1)
    (p : Decision S A) (n t : ℕ) : Boxed (value M C p n t) n := by
  induction n generalizing t with
  | zero => exact ⟨stronglyMeasurable_const, fun _ => by simp [value]⟩
  | succ n ih =>
    rw [value, Nat.cast_succ, add_comm (n : ℝ)]
    exact (hc.plus ((ih (t+1)).next M t)).obs p t

theorem actionBounds (M : ProcessLaw S A) {C : S × A → ℝ} (hc : Boxed C 1)
    (p : Decision S A) {T t : ℕ} (ht : t < T) :
    Boxed (actionValue M C p T t) T := by
  have b := hc.plus ((valueBounds M hc p (T-(t+1)) (t+1)).next M t)
  refine ⟨b.1, fun z => ⟨(b.2 z).1, (b.2 z).2.trans ?_⟩⟩
  exact_mod_cast (show 1 + (T - (t+1)) ≤ T by omega)

theorem average_mul {T : ℕ} (hT : 0 < T) (x : ℕ → ℝ) :
    (T : ℝ) * average T x = ∑ t ∈ Finset.range T, x t := by
  unfold average
  exact mul_div_cancel₀ _ (by positivity : (T : ℝ) ≠ 0)

theorem splitStep (M : ProcessLaw S A) (p : Decision S A) (t : ℕ)
    {C : S × A → ℝ} (hc : Boxed C 1) {f : S → ℝ} {B : ℝ} (b : Boxed f B) :
    (∫ s, observe p t (C + future M t f) s ∂states M p t) =
    (∫ s, observe p t C s ∂states M p t) + ∫ s, f s ∂states M p (t+1) := by
  let : IsMarkovKernel (p.act t) := p.markov t
  let : IsProbabilityMeasure (states M p t) := states_prob M p t
  have d := b.next M t
  rw [stepMean M p t b, ← integral_add ((hc.obs p t).int _) ((d.obs p t).int _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s =>
    integral_add ((hc.slice s).int _) ((d.slice s).int _)

noncomputable def advantage (M : ProcessLaw S A) (C : S × A → ℝ) (T : ℕ)
    (p q : Decision S A) (t : ℕ) (s : S) : ℝ :=
  observe p t (actionValue M C q T t) s - observe q t (actionValue M C q T t) s

theorem telescoping (M : ProcessLaw S A) {C : S × A → ℝ} (hc : Boxed C 1) (T : ℕ)
    (p q : Decision S A) :
    (∑ t ∈ Finset.range T, ∫ s, advantage M C T p q t s ∂states M p t) =
    bill M C T p - ∫ s, value M C q T 0 s ∂M.initial := by
  let F := fun t => ∫ s, value M C q (T-t) t s ∂states M p t
  have hF : F T = 0 := by simp [F, value]
  have h0 : F 0 = ∫ s, value M C q T 0 s ∂M.initial := by simp [F, states]
  calc
    _ = ∑ t ∈ Finset.range T, ((∫ s, observe p t C s ∂states M p t) +
        (F (t+1) - F t)) := by
      apply Finset.sum_congr rfl
      intro t ht
      have lt := Finset.mem_range.mp ht
      let : IsProbabilityMeasure (states M p t) := states_prob M p t
      have b := actionBounds M hc q lt
      have eq : observe q t (actionValue M C q T t) = value M C q (T-t) t := by
        rw [show T-t = T-(t+1)+1 by omega, value]
        rfl
      unfold advantage
      rw [integral_sub ((b.obs p t).int _) ((b.obs q t).int _), eq]
      unfold actionValue
      rw [splitStep M p t hc (valueBounds M hc q _ _), add_sub_assoc]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub, hF, h0, zero_sub, ← sub_eq_add_neg]; rfl

theorem compareBill (M : ProcessLaw S A) {C : S × A → ℝ} (hc : Boxed C 1)
    {T : ℕ} (hT : 0 < T) (p q : Decision S A) (σ u : ℝ) (loss : ℕ → S → ℝ)
    (hi : ∀ t < T, Integrable (loss t) (states M p t))
    (h : ∀ t < T, ∀ᵐ s ∂states M p t, σ * advantage M C T p q t s ≤ u * loss t s) :
    σ * (bill M C T p - bill M C T q) ≤ u * T * risk M T p loss := by
  have hq := telescoping M hc T q q
  simp only [advantage, sub_self, integral_zero, Finset.sum_const_zero] at hq
  rw [sub_eq_zero.mp hq.symm, ← telescoping M hc T p q, mul_assoc, risk, average_mul hT,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro t ht
  have lt := Finset.mem_range.mp ht
  let : IsProbabilityMeasure (states M p t) := states_prob M p t
  have b := actionBounds M hc q lt
  have bi : Integrable (advantage M C T p q t) (states M p t) :=
    ((b.obs p t).int _).sub ((b.obs q t).int _)
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono_ae (bi.const_mul _) ((hi t lt).const_mul _) (h t lt)

open scoped Classical

noncomputable def mistake (z : A × A) : ℝ := if z.2 = z.1 then 0 else 1

theorem mistakeBounds [MeasurableEq A] : Boxed (mistake (A := A)) 1 := by
  refine ⟨(Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
    measurable_const measurable_const).stronglyMeasurable, ?_⟩
  intro z
  unfold mistake
  split <;> simp

noncomputable def errorProb (p : Decision S A) (t : ℕ) (s : S) (label : A) : ℝ :=
  ∫ a, mistake (label,a) ∂p.act t s

noncomputable def disagree (p e : Decision S A) (t : ℕ) (s : S) : ℝ :=
  ∫ b, errorProb p t s b ∂e.act t s

theorem labelGap [MeasurableEq A] (p : Decision S A) (t : ℕ) (s : S) (b : A)
    {g : S × A → ℝ} {B : ℝ} (bg : Boxed g B)
    (u : ℝ) (h : ∀ a, g (s,a) - g (s,b) ≤ u) :
    observe p t g s - g (s,b) ≤ u * errorProb p t s b := by
  let : IsMarkovKernel (p.act t) := p.markov t
  have i := (bg.slice s).int (p.act t s)
  have j := (mistakeBounds.slice b).int (p.act t s)
  have h' : (∫ a, g (s,a) - g (s,b) ∂p.act t s) ≤
      ∫ a, u * mistake (b,a) ∂p.act t s := by
    refine integral_mono (i.sub (integrable_const _)) (j.const_mul _) ?_
    intro a
    change g (s,a) - g (s,b) ≤ u * (if a = b then 0 else 1)
    split
    · subst a; simp
    · simpa using h a
  rw [integral_sub i (integrable_const _), integral_const_mul] at h'
  simpa [observe, errorProb] using h'

noncomputable def detDecision (e : ℕ → S → A) (he : ∀ t, Measurable (e t)) : Decision S A :=
  { act := fun t => Kernel.deterministic (e t) (he t)
    markov := fun t => inferInstance }

lemma observe_det (e : ℕ → S → A) (he : ∀ t, Measurable (e t)) (t : ℕ) (s : S)
    (g : S × A → ℝ) (hg : StronglyMeasurable (fun a => g (s,a))) :
    observe (detDecision e he) t g s = g (s, e t s) := by
  change (∫ a, g (s, a) ∂Measure.dirac (e t s)) = g (s, e t s)
  exact integral_dirac' _ _ hg

lemma disagree_det [MeasurableEq A] (p : Decision S A) (e : ℕ → S → A)
    (he : ∀ t, Measurable (e t)) (t : ℕ) (s : S) :
    disagree p (detDecision e he) t s = errorProb p t s (e t s) := by
  let : IsMarkovKernel (p.act t) := p.markov t
  simp [disagree, errorProb, detDecision, Kernel.deterministic_apply]


-- counterexample objects for the general-policy reading of Theorem 2.2
noncomputable def M0 : ProcessLaw Unit Bool where
  initial := Measure.dirac ()
  init_prob := inferInstance
  move := fun _ => Kernel.const (Unit × Bool) (Measure.dirac ())
  markov := fun _ => inferInstance

noncomputable def p0 : Decision Unit Bool where
  act := fun _ => Kernel.deterministic (fun _ => true) measurable_const
  markov := fun _ => inferInstance

noncomputable def μ0 : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac true + (1/2 : ℝ≥0∞) • Measure.dirac false

example : IsProbabilityMeasure μ0 := by
  constructor
  simp [μ0, ENNReal.inv_two_add_inv_two]

noncomputable def q0 : Decision Unit Bool where
  act := fun _ => Kernel.const Unit μ0
  markov := fun _ => by
    haveI : IsProbabilityMeasure μ0 := ⟨by simp [μ0, ENNReal.inv_two_add_inv_two]⟩
    infer_instance

/-- Theorem 2.2 (thmforward): the expert π* is an arbitrary policy (a decision kernel,
    possibly stochastic), as in the printed statement and the policy class Π. -/
def claim_2 : Prop :=
  ∀ (S A : Type) [MeasurableSpace S] [MeasurableSpace A] [MeasurableEq A]
    (M : ProcessLaw S A) (p q : Decision S A) (C : S × A → ℝ)
    (T : ℕ) (loss : ℕ → S → ℝ) (ε u : ℝ),
    0 < T → Boxed C 1 →
    (∀ t < T, ∀ s, disagree p q t s ≤ loss t s) →
    (∀ t < T, Integrable (loss t) (states M p t)) →
    risk M T p loss = ε →
    (∀ t < T, ∀ᵐ s ∂states M p t, ∀ a,
      actionValue M C q T t (s,a) -
        observe q t (actionValue M C q T t) s ≤ u) →
    bill M C T p ≤ bill M C T q + u * T * ε

noncomputable def C0 : Unit × Bool → ℝ := fun z => if z.2 then 1 else 0
noncomputable def loss0 : ℕ → Unit → ℝ := fun _ _ => (1:ℝ)/2

example : Boxed C0 1 := by
  refine ⟨?_, ?_⟩
  · unfold C0
    fun_prop
  · intro z
    unfold C0
    split <;> norm_num

lemma disagree_p0_q0 (t : ℕ) (s : Unit) : disagree p0 q0 t s = 1/2 := by
  have hinner : ∀ b : Bool, errorProb p0 t s b = (if true = b then (0:ℝ) else 1) := by
    intro b
    simp [errorProb, p0, mistake]
  haveI h1 : IsFiniteMeasure ((1/2 : ℝ≥0∞) • Measure.dirac (true : Bool)) := ⟨by simp⟩
  haveI h2 : IsFiniteMeasure ((1/2 : ℝ≥0∞) • Measure.dirac (false : Bool)) := ⟨by simp⟩
  simp only [disagree, q0, μ0, Kernel.const_apply, hinner]
  rw [MeasureTheory.integral_add_measure Integrable.of_finite Integrable.of_finite,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num

lemma integral_μ0 (f : Bool → ℝ) :
    ∫ b, f b ∂μ0 = (1/2) * f true + (1/2) * f false := by
  haveI h1 : IsFiniteMeasure ((1/2 : ℝ≥0∞) • Measure.dirac (true : Bool)) := ⟨by simp⟩
  haveI h2 : IsFiniteMeasure ((1/2 : ℝ≥0∞) • Measure.dirac (false : Bool)) := ⟨by simp⟩
  rw [μ0, MeasureTheory.integral_add_measure Integrable.of_finite Integrable.of_finite,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num

example (s : Unit) : observe q0 0 C0 s = 1/2 := by
  simp only [observe, q0, C0, Kernel.const_apply]
  rw [integral_μ0]
  norm_num

example (s : Unit) : observe p0 0 C0 s = 1 := by
  simp [observe, p0, C0, mistake]

lemma bill_M0_C0_p0 : bill M0 C0 1 p0 = 1 := by
  simp [bill, observe, p0, C0, states, M0, MeasureTheory.integral_dirac]

lemma bill_M0_C0_q0 : bill M0 C0 1 q0 = 1/2 := by
  simp [bill, observe, q0, states, M0, C0, Kernel.const_apply, integral_μ0]

example : risk M0 1 p0 loss0 = 1/2 := by
  simp [risk, average, states, M0, loss0, MeasureTheory.integral_dirac]

lemma actionValue_M0_q0_zero (s : Unit) (a : Bool) : actionValue M0 C0 q0 1 0 (s,a) = C0 (s,a) := by
  simp [actionValue, future, value, M0]

lemma observe_q0_zero_actionValue (s : Unit) : observe q0 0 (actionValue M0 C0 q0 1 0) s = 1/2 := by
  simp only [observe, q0, Kernel.const_apply]
  rw [integral_μ0]
  simp [actionValue, future, value, C0, M0]

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hC : Boxed C0 1 := by
    refine ⟨?_, ?_⟩
    · unfold C0
      fun_prop
    · intro z
      unfold C0
      split <;> norm_num
  have hdis : ∀ t < (1:ℕ), ∀ s : Unit, disagree p0 q0 t s ≤ loss0 t s := by
    intro t _ s
    simp [loss0, disagree_p0_q0]
  have hcond : ∀ t < (1:ℕ), ∀ᵐ s ∂states M0 p0 t, ∀ a : Bool,
      actionValue M0 C0 q0 1 t (s,a) -
        observe q0 t (actionValue M0 C0 q0 1 t) s ≤ (1:ℝ)/2 := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    apply Filter.Eventually.of_forall
    intro s a
    rw [actionValue_M0_q0_zero, observe_q0_zero_actionValue]
    unfold C0
    cases a <;> norm_num
  have H := h Unit Bool M0 p0 q0 C0 1 loss0 (1/2) (1/2)
    (by norm_num) hC hdis
    (fun t _ => by
      let : IsProbabilityMeasure (states M0 p0 t) := states_prob M0 p0 t
      exact integrable_const _)
    (by
      simp [risk, average, states, M0, loss0, MeasureTheory.integral_dirac])
    hcond
  simp only [bill_M0_C0_p0, bill_M0_C0_q0] at H
  norm_num at H

end Audit.A4069
