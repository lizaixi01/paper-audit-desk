import Mathlib
import Audit.A3069
import Audit.A3069s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3069s11

open MeasureTheory Filter Topology

private noncomputable def discrete {A : Type} [Fintype A] [MeasurableSpace A]
    (f : A → ℝ) : Measure A :=
  Measure.sum fun a => ENNReal.ofReal (f a) • Measure.dirac a

private theorem discreteAtom {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (f : A → ℝ) (a : A) :
    discrete f {a} = ENNReal.ofReal (f a) := by
  classical
  rw [discrete,Measure.sum_apply_of_countable,tsum_fintype,Finset.sum_eq_single a]
  · simp
  · intro x _ h
    simp [Measure.dirac_apply,h]
  · simp

private theorem discreteProb {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A → ℝ} (pos : ∀ a, 0 ≤ f a) (total : ∑ a, f a = 1) :
    IsProbabilityMeasure (discrete f) := by
  constructor
  rw [discrete,Measure.sum_apply_of_countable,tsum_fintype]
  calc
    _ = ∑ a, ENNReal.ofReal (f a) := by
      apply Finset.sum_congr rfl
      intro _ _
      simp
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => pos x),total,ENNReal.ofReal_one]

private theorem probTotal {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] :
    ∑ a, (μ {a}).toReal = 1 := by
  have h : ∑ a, μ {a} = 1 := by
    have hu := DFunLike.congr_fun (Measure.sum_smul_dirac μ) Set.univ
    rw [Measure.sum_apply_of_countable,tsum_fintype] at hu
    simpa using hu
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ {a}),h,ENNReal.toReal_one]

private theorem fiberSum {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ρ : Measure (A × A)) (a : A)
    (p : A × A → A) (v : A → A × A) (inj : Function.Injective v)
    (fiber : p ⁻¹' {a} = Set.range v) :
    (Measure.map p ρ) {a} = ∑ b, ρ {v b} := by
  rw [Measure.map_apply (measurable_of_countable p) (measurableSet_singleton a),fiber]
  have e : Set.range v = ⋃ b ∈ (Finset.univ : Finset A), ({v b} : Set (A × A)) := by
    ext x
    simp [Set.mem_range,eq_comm]
  rw [e]
  exact measure_biUnion_finset (Set.pairwiseDisjoint_singleton_iff_injOn.mpr inj.injOn)
    (fun b _ => measurableSet_singleton (v b))

private theorem rowSum {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ρ : Measure (A × A)) (a : A) :
    (Measure.map Prod.fst ρ) {a} = ∑ b, ρ {(a,b)} := by
  refine fiberSum ρ a Prod.fst (fun b => (a,b)) (fun x y h => congrArg Prod.snd h) ?_
  ext ⟨x,y⟩
  simp [Set.mem_range,eq_comm]

private theorem colSum {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ρ : Measure (A × A)) (b : A) :
    (Measure.map Prod.snd ρ) {b} = ∑ a, ρ {(a,b)} := by
  refine fiberSum ρ b Prod.snd (fun a => (a,b)) (fun x y h => congrArg Prod.fst h) ?_
  ext ⟨x,y⟩
  simp [Set.mem_range,eq_comm]

private theorem toMeasures (h : Audit.A3069.claim_11) :
    Audit.A3069s11.claim_1 := by
  intro A inst dec m ds μn μ pn p lim
  let w (n : ℕ) (a : A) := (μn n {a}).toReal
  let q (a : A) := (μ {a}).toReal
  haveI : IsProbabilityMeasure μ := p
  haveI (n : ℕ) : IsProbabilityMeasure (μn n) := pn n
  obtain ⟨r,pos,total,first,second,conv⟩ :=
    h w q (fun _ _ => ENNReal.toReal_nonneg) (fun n => probTotal (μn n))
      (fun _ => ENNReal.toReal_nonneg) (probTotal μ)
      (fun a => (ENNReal.tendsto_toReal (measure_ne_top μ {a})).comp (lim a))
  refine ⟨fun n => discrete (r n),fun n => discreteProb (pos n) (total n),?_,?_,?_⟩
  · intro n
    apply Measure.ext_of_singleton
    intro a
    rw [rowSum]
    simp only [discreteAtom]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => pos n (a,b)),first]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  · intro n
    apply Measure.ext_of_singleton
    intro b
    rw [colSum]
    simp only [discreteAtom]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => pos n (a,b)),second]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  · intro a b
    simp only [discreteAtom]
    have t := (ENNReal.continuous_ofReal.tendsto _).comp (conv a b)
    by_cases e : a = b
    · simpa [Function.comp_def,e,q,ENNReal.ofReal_toReal (measure_ne_top μ _)] using t
    · simpa [Function.comp_def,e] using t

private theorem toWeights (h : Audit.A3069s11.claim_1) :
    Audit.A3069.claim_11 := by
  classical
  intro A f u v pu su pv sv lim
  letI : MeasurableSpace A := ⊤
  haveI : DiscreteMeasurableSpace A := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have cv (a : A) : Tendsto (fun n => discrete (u n) {a}) atTop (𝓝 (discrete v {a})) := by
    simp only [discreteAtom]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (lim a)
  obtain ⟨ρ,pr,fst,snd,conv⟩ := h A (fun n => discrete (u n)) (discrete v)
    (fun n => discreteProb (pu n) (su n)) (discreteProb pv sv) cv
  haveI (n : ℕ) : IsProbabilityMeasure (ρ n) := pr n
  refine ⟨fun n p => (ρ n {p}).toReal,fun _ _ => ENNReal.toReal_nonneg,
    fun n => probTotal (ρ n),?_,?_,?_⟩
  · intro n a
    rw [← ENNReal.toReal_sum (fun b _ => measure_ne_top (ρ n) {(a,b)}),
      ← rowSum,fst,discreteAtom,ENNReal.toReal_ofReal (pu n a)]
  · intro n b
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top (ρ n) {(a,b)}),
      ← colSum,snd,discreteAtom,ENNReal.toReal_ofReal (pv b)]
  · intro a b
    have bd : (if a = b then discrete v {a} else 0) ≠ ⊤ := by
      split <;> simp [discreteAtom]
    have t := (ENNReal.tendsto_toReal bd).comp (conv a b)
    by_cases e : a = b
    · simpa [Function.comp_def,e,discreteAtom,ENNReal.toReal_ofReal (pv b)] using t
    · simpa [Function.comp_def,e] using t

theorem solution : Audit.A3069.claim_11 ↔ Audit.A3069s11.claim_1 := by
  constructor
  · intro h
    exact toMeasures h
  · intro h
    exact toWeights h

end Sub.S3069s11
