import Mathlib
import Audit.A3450
import Audit.A3450s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s22

open MeasureTheory ProbabilityTheory Finset
variable {K Ω : Type} [Fintype K] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : K → ℝ} {V : K → Ω → ℝ} {p : ℝ}

private theorem bound {a b : ℝ} (hb : 0 ≤ b) {f : Ω → ℝ} (hf : Measurable f)
    (h : ∀ ω, 0 ≤ f ω ∧ f ω ≤ a) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal b ↔ (∫ ω, f ω ∂μ) ≤ b := by
  have hI : Integrable f μ := (integrable_const a).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h ω).1]
      exact (h ω).2))
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun ω => (h ω).1),
    ENNReal.ofReal_le_ofReal_iff hb]

private theorem bridges (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hc : ∀ y, 0 < C y) (hm : ∀ y, Measurable (V y))
    (hv : ∀ y ω, V y ω = C y ∨ V y ω = 0) {b : ℝ} (hb : 0 ≤ b) :
    ((∫⁻ ω, ENNReal.ofReal (∑ i, V i ω) ∂μ) ≤ ENNReal.ofReal (3 / 2) ↔
      (∫ ω, (∑ i, V i ω) ∂μ) ≤ 3 / 2) ∧
    ((∫⁻ ω, ENNReal.ofReal (max ((∑ i, V i ω) - 2) 0) ∂μ) ≤ ENNReal.ofReal b ↔
      (∫ ω, max ((∑ i, V i ω) - 2) 0 ∂μ) ≤ b) := by
  have ms : Measurable (fun ω => ∑ i, V i ω) := univ.measurable_sum (fun i _ => hm i)
  have hs (ω : Ω) : 0 ≤ (∑ i, V i ω) ∧ (∑ i, V i ω) ≤ ∑ i, C i := by
    constructor
    · apply sum_nonneg
      intro i _
      rcases hv i ω with h|h <;> rw [h] <;> first | exact (hc i).le | exact le_rfl
    · apply sum_le_sum
      intro i _
      rcases hv i ω with h|h <;> rw [h] <;> first | exact le_rfl | exact (hc i).le
  refine ⟨bound (by norm_num) ms hs, bound (a := ∑ i, C i) hb
    ((ms.sub measurable_const).max measurable_const) ?_⟩
  intro ω
  have v := hs ω
  exact ⟨le_max_right _ _,max_le (by linarith) (v.1.trans v.2)⟩

private theorem mset (hv : ∀ i, Measurable (V i)) (i : K) (r : ℝ) :
    MeasurableSet {ω | V i ω = r} := (hv i) (measurableSet_singleton r)

private theorem binaryAE (hc : ∀ y, 0 < C y) (hm : ∀ y, Measurable (V y))
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : ∀ i, μ {ω | V i ω = C i} = ENNReal.ofReal p)
    (hz : ∀ i, μ {ω | V i ω = 0} = ENNReal.ofReal (1-p)) :
    ∀ᵐ ω ∂μ, ∀ i, V i ω = C i ∨ V i ω = 0 := by
  apply Filter.eventually_all.mpr
  intro i
  have hd : Disjoint {ω | V i ω = C i} {ω | V i ω = 0} := by
    rintro _ ha' hz' ω hω
    exact (hc i).ne ((hz' hω : V i ω = 0).symm.trans (ha' hω))
  rw [ae_iff]
  change μ ({ω | V i ω = C i} ∪ {ω | V i ω = 0})ᶜ = 0
  rw [measure_compl ((mset hm i _).union (mset hm i _)) (measure_ne_top μ _),
    measure_union hd (mset hm i 0),ha,hz,← ENNReal.ofReal_add hp (sub_nonneg.mpr hp')]
  simp

private theorem prodForm (V : K → Ω → ℝ) (C : K → ℝ)
    (hp : 0 ≤ p) (ha : ∀ i, μ {ω | V i ω = C i} = ENNReal.ofReal p) (s : Finset K) :
    (∏ i ∈ s, μ {ω | V i ω = C i}) = ENNReal.ofReal (p ^ s.card) := by
  simp only [ha, prod_const, ENNReal.ofReal_pow hp]

private theorem fromEvents (h : Audit.A3450.claim_22) : Audit.A3450s22.claim_1 := by
  intro p α K Ω _ _ μ pr V C hp hp' hα hα' hc hc' hm ha hz hi hs
  classical
  let A (i : K) := {ω | V i ω = C i}
  have hmA (i : K) : MeasurableSet (A i) := mset hm i _
  have hiA : iIndepSet A μ := (iIndepSet_iff_meas_biInter hmA).mpr (fun s =>
    (hi s).trans (prodForm V C hp ha s).symm)
  let W (i : K) := (fun r : ℝ => C i * r) ∘ (A i).indicator (fun _ => (1 : ℝ))
  have hiW : iIndepFun W μ := (hiA.iIndepFun_indicator (β := ℝ)).comp
    (fun i r => C i * r) (fun i => measurable_const.mul measurable_id)
  have hw (i : K) (ω : Ω) : W i ω = if ω ∈ A i then C i else 0 := by
    classical
    by_cases hω : ω ∈ A i <;> simp [W,hω]
  have hmW (i : K) : Measurable (W i) :=
    (measurable_const.mul measurable_id).comp (measurable_const.indicator (hmA i))
  have hvW (i : K) (ω : Ω) : W i ω = C i ∨ W i ω = 0 := by
    rw [hw]
    split <;> simp
  have haW (i : K) : μ.real {ω | W i ω = C i} = p := by
    have e : {ω | W i ω = C i} = A i := by
      ext ω
      simp only [Set.mem_setOf_eq,hw]
      split <;> simp [*,(hc i).ne]
    rw [e,measureReal_def,show μ (A i) = _ from ha i, ENNReal.toReal_ofReal hp]
  have eq : ∀ᵐ ω ∂μ, (∑ i, V i ω) = ∑ i, W i ω := by
    filter_upwards [binaryAE hc hm hp hp' ha hz] with ω hv
    apply sum_congr rfl
    intro i _
    rw [hw]
    rcases hv i with e|e <;> simp [A,e,(hc i).ne]
  have tail : 0 ≤ 14 * α * Real.exp (-1 / (14 * α)) := by positivity
  obtain ⟨r,t⟩ := bridges μ hc hmW hvW tail
  apply (lintegral_congr_ae (f := fun ω => ENNReal.ofReal (max ((∑ i, V i ω) - 2) 0))
    (g := fun ω => ENNReal.ofReal (max ((∑ i, W i ω) - 2) 0))
    (eq.mono (fun ω he => by simp only [he]))).le.trans
  apply t.mpr
  rw [neg_div]
  refine h Ω μ K p α hp hp' hα hα' C W (fun i => ⟨hc i,hc' i⟩) hiW hmW hvW haW (r.mp ?_)
  exact (lintegral_congr_ae (f := fun ω => ENNReal.ofReal (∑ i, W i ω))
    (g := fun ω => ENNReal.ofReal (∑ i, V i ω))
    (eq.mono (fun ω he => congrArg ENNReal.ofReal he.symm))).le.trans hs

theorem solution : Audit.A3450.claim_22 ↔ Audit.A3450s22.claim_1 := by
  refine ⟨fromEvents,?_⟩
  intro h Ω _ μ pr K _ p α hp hp' hα hα' C V hc hi hm hv ha hs
  have pa (i : K) : μ {ω | V i ω = C i} = ENNReal.ofReal p := by
    rw [← ha i, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have pz (i : K) : μ {ω | V i ω = 0} = ENNReal.ofReal (1-p) := by
    have e : {ω | V i ω = 0} = {ω | V i ω = C i}ᶜ := by
      ext ω
      rcases hv i ω with h|h <;> simp [h,(hc i).1.ne,(hc i).1.ne']
    rw [e,measure_compl (mset hm i _) (measure_ne_top μ _),pa,
      ENNReal.ofReal_sub _ hp, ENNReal.ofReal_one, measure_univ]
  have hi' (s : Finset K) : μ (⋂ i ∈ s, {ω | V i ω = C i}) = ENNReal.ofReal (p ^ s.card) := by
    refine Eq.trans ?_ (prodForm V C hp pa s)
    apply hi.meas_biInter
    exact fun i _ => ⟨{C i},measurableSet_singleton _,rfl⟩
  have tail : 0 ≤ 14 * α * Real.exp (-1 / (14 * α)) := by positivity
  obtain ⟨r,t⟩ := bridges μ (fun i => (hc i).1) hm hv tail
  rw [← neg_div]
  exact t.mp (h p α K Ω μ pr V C hp hp' hα hα' (fun i => (hc i).1) (fun i => (hc i).2)
    hm pa pz hi' (r.mpr hs))

end Sub.S3450s22
