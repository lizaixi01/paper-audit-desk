import Audit.A11169
import Audit.A11169s1
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11276

open Audit.A11169 Audit.A11169s1 MeasureTheory Finset ProbabilityTheory
open scoped ENNReal Classical
variable {p n : ℕ} {q : ℝ} {H : Finset (Fin p)}

lemma sameSel (b : Bool) (q : ℝ) (w : Fin p → ℝ) :
    knockSelect b q w = select34 w q (if b then 1 else 0) := by
  ext i
  rw [knock_select_iff]
  simp only [select34,mem_filter,mem_univ,true_and,knockGap,sub_nonpos]
  constructor
  · rintro ⟨j,hj,hq,hi⟩
    exact ⟨_,⟨hj,⟨j,rfl⟩,Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,hq⟩,hi⟩
  · rintro ⟨t,⟨ht,⟨j,rfl⟩,_,hq⟩,hi⟩
    exact ⟨j,ht,hq,hi⟩

lemma sameLoss (H : Finset (Fin p)) (hq : 0 < q) (w : Fin p → ℝ) (b : Bool) :
    knockFDP b H q w = if b then ordinary34 w H q else modified34 w H q := by
  have hm (S : Finset (Fin p)) : H.filter (fun i => i ∈ S) = S ∩ H := by ext; simp [and_comm]
  unfold knockFDP knockDen
  rw [hm,sameSel]
  cases b <;> simp [modified34,ordinary34,hq.ne']

lemma mFDP (b : Bool) (H : Finset (Fin p)) (q : ℝ) :
    Measurable (knockFDP b H q) := by
  have hm (A : Finset (Fin p)) :
      Measurable (fun w => ((A.filter (fun i => i ∈ knockSelect b q w)).card:ℝ)) := by
    simp only [Finset.natCast_card_filter]
    exact Finset.measurable_fun_sum _ (fun i _ =>
      Measurable.ite (knock_select_meas b q i) measurable_const measurable_const)
  have hu : Measurable (fun w : Fin p → ℝ => ((knockSelect b q w).card:ℝ)) := by
    simpa using hm univ
  apply (hm H).div
  unfold knockDen
  cases b
  · exact hu.add measurable_const
  · exact hu.max measurable_const

lemma unitFDP (b : Bool) (H : Finset (Fin p)) (hq : 0 < q) (w : Fin p → ℝ) :
    |knockFDP b H q w| ≤ 1 := by
  have hs : H.filter (fun i => i ∈ knockSelect b q w) ⊆ knockSelect b q w :=
    fun _ h => (mem_filter.mp h).2
  have hu : ((H.filter (fun i => i ∈ knockSelect b q w)).card:ℝ) ≤
      (knockSelect b q w).card := by exact_mod_cast card_le_card hs
  have hp := knock_den_pos b q hq w
  unfold knockFDP
  rw [abs_of_nonneg (by positivity),div_le_iff₀ hp,one_mul]
  refine hu.trans ?_
  unfold knockDen
  split
  · exact le_max_left _ _
  · exact le_add_of_nonneg_right (by positivity)

lemma intFDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → Fin p → ℝ} (hW : Measurable W) (b : Bool) (H : Finset (Fin p)) (hq : 0 < q) :
    Integrable (fun ω => knockFDP b H q (W ω)) P := by
  refine Integrable.of_bound ((mFDP b H q).comp hW).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using unitFDP b H hq (W ω)

lemma fromSymmetry (hc : Audit.A11169s1.claim_1.{0,0}) : Audit.A11169.claim_1 := by
  intro n p P inst W H q hK hH hW ha hq
  let μ := mxSample n P
  have : IsProbabilityMeasure μ := by unfold μ mxSample; infer_instance
  have hf (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) (s : Finset (Fin p)) (hs : s ⊆ H) :
      IdentDistrib W (fun d => flip34 s (W d)) (μ.restrict (mxY ⁻¹' B)) (μ.restrict (mxY ⁻¹' B)) := by
    have hm : Measurable (fun d => flip34 s (W d)) := by
      apply measurable_pi_iff.mpr
      intro j
      unfold flip34
      by_cases h : j ∈ s
      · simp only [h,ite_true]
        exact (measurable_pi_iff.mp hW j).neg
      simp only [h,ite_false]
      exact measurable_pi_iff.mp hW j
    exact ⟨hW.aemeasurable,hm.aemeasurable,
      (mxFlip_law P hK W hW ha B hB s (fun j hj a => (hH a j).mp (hs hj))).symm⟩
  have hr (b : Bool) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
      (∫ d in mxY ⁻¹' B, knockFDP b H q (W d) ∂μ) ≤ ∫ _d in mxY ⁻¹' B, q ∂μ := by
    rcases le_total q 1 with h|h
    · have h' := hc p H _ _ μ mxY W mxY_meas hW hf q hq.le h B hB
      rw [setIntegral_const,smul_eq_mul,mul_comm]
      cases b
      · simpa only [sameLoss H hq,Bool.false_eq_true,ite_false] using h'.1
      · simpa only [sameLoss H hq,ite_true] using h'.2
    · exact integral_mono (intFDP hW b H hq) (integrable_const _)
        (fun d => (le_abs_self _).trans ((unitFDP b H hq (W d)).trans h))
  have all (b : Bool) : mxControl P W H q b := by
    refine ⟨intFDP hW b H hq,?_,hr b⟩
    change (∫ d, knockFDP b H q (W d) ∂μ) ≤ q
    simpa using hr b Set.univ MeasurableSet.univ
  exact ⟨all false,all true⟩

noncomputable def sg (s : Finset (Fin p)) (j : Fin p) : ℝ :=
  if j ∈ s then -1 else 1

noncomputable def obs (H : Finset (Fin p)) (x : Fin p → ℝ) : ℝ :=
  if ∀ j, j ∉ H → x j = 1 then 0 else 1

noncomputable def draw (H s : Finset (Fin p)) : MxRow p :=
  ((sg s,-sg s),obs H (sg s))

noncomputable def mass (p : ℕ) : ℝ≥0∞ :=
  ((univ : Finset (Finset (Fin p))).card : ℝ≥0∞)⁻¹

noncomputable def randomRow (H : Finset (Fin p)) : Measure (MxRow p) :=
  mass p • ∑ s, Measure.dirac (draw H s)

lemma massPos (p : ℕ) : 0 < mass p ∧ mass p ≠ ∞ := by
  have h : 0 < ((univ : Finset (Finset (Fin p))).card:ℝ≥0∞) := by
    exact_mod_cast (Finset.card_pos.mpr univ_nonempty)
  exact ⟨ENNReal.inv_pos.mpr (by simp),ENNReal.inv_ne_top.mpr h.ne'⟩

lemma rowProb (H : Finset (Fin p)) : IsProbabilityMeasure (randomRow H) := by
  constructor
  rw [randomRow,smul_apply,sum_apply]
  have h : 0 < ((univ : Finset (Finset (Fin p))).card:ℝ≥0∞) := by
    exact_mod_cast (Finset.card_pos.mpr univ_nonempty)
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),sum_const,nsmul_eq_mul,
    mul_one,smul_eq_mul,mass]
  exact ENNReal.inv_mul_cancel h.ne' (by simp)

lemma mObs (H : Finset (Fin p)) : Measurable (obs H) := by
  have h : MeasurableSet {x : Fin p → ℝ | ∀ j, j ∉ H → x j = 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  exact Measurable.ite h measurable_const measurable_const

lemma drawObs (H s : Finset (Fin p)) :
    (draw H s).2 = 0 ↔ s ⊆ H := by
  change obs H (sg s) = 0 ↔ _
  have he : (∀ j, j ∉ H → sg s j = 1) ↔ s ⊆ H := by
    constructor
    · intro h j hj
      by_contra hn
      have := h j hn
      norm_num [sg,hj] at this
    · intro h i hi
      exact ite_eq_right (fun h' => hi (h h'))
  simp [obs,he]

lemma atomExt {H : Finset (Fin p)} {A B : Set (MxRow p)}
    (h : ∀ s, draw H s ∈ A ↔ draw H s ∈ B) : randomRow H A = randomRow H B := by
  simp only [randomRow,smul_apply,sum_apply]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp [Measure.dirac_apply,Set.indicator,h s]

noncomputable def obsG (H : Finset (Fin p)) (B : Set ℝ) :=
  (obs H ⁻¹' B).indicator (1 : (Fin p → ℝ) → ℝ≥0∞)

lemma given (H : Finset (Fin p)) (B : Set ℝ) (hB : MeasurableSet B) :
    mxGivenX (randomRow H) B (obsG H B) := by
  have h := (mObs H) hB
  refine ⟨measurable_const.indicator h,?_⟩
  intro A hA
  rw [obsG,lintegral_indicator_one h,Measure.restrict_apply h,
    Measure.map_apply measurable_fst (h.inter hA),
    Measure.map_apply measurable_fst (measurable_fst (h.inter hA))]
  apply atomExt
  intro s
  simp [draw,and_comm]

lemma pairGiven (H : Finset (Fin p)) (B : Set ℝ) (hB : MeasurableSet B)
    (A : Set (MxPair p)) (hA : MeasurableSet A) :
    randomRow H (A ×ˢ B) = ∫⁻ z in A, obsG H B z.1 ∂((randomRow H).map Prod.fst) := by
  have h : MeasurableSet ((Prod.fst : MxPair p → Fin p → ℝ) ⁻¹' (obs H ⁻¹' B)) := measurable_fst ((mObs H) hB)
  have he : (fun z : MxPair p => obsG H B z.1) =
      (Prod.fst ⁻¹' (obs H ⁻¹' B)).indicator (1 : MxPair p → ℝ≥0∞) := by
    ext z; simp [obsG,Set.indicator]
  rw [he,lintegral_indicator_one h,Measure.restrict_apply h,Measure.map_apply measurable_fst (h.inter hA)]
  apply atomExt
  intro s
  simp [draw,and_comm]

lemma exRow (H : Finset (Fin p)) : mxKnockoffs (randomRow H) := by
  refine ⟨?_,fun B hB => ⟨obsG H B,given H B hB,pairGiven H B hB⟩⟩
  intro u
  ext A hA
  rw [Measure.map_apply (mxSwap_meas u) hA,Measure.map_apply measurable_fst ((mxSwap_meas u) hA),
    Measure.map_apply measurable_fst hA]
  simp only [randomRow,smul_apply,sum_apply]
  congr 1
  apply Finset.sum_bijective (symmDiff u) (Function.Involutive.bijective (symmDiff_symmDiff_cancel_left u))
    (by simp)
  intro t _
  have he : mxSwap u (draw H t).1 = (draw H (symmDiff u t)).1 := by
    ext i <;> by_cases hi : i ∈ u <;> by_cases ht : i ∈ t <;>
      simp [mxSwap,sg,draw,hi,ht,Finset.mem_symmDiff]
  simp [Measure.dirac_apply,Set.indicator,he]

lemma observable {H : Finset (Fin p)} {B : Set ℝ} (hB : MeasurableSet B)
    {g : (Fin p → ℝ) → ℝ≥0∞} (hg : mxGivenX (randomRow H) B g)
    (s : Finset (Fin p)) : g (sg s) = obsG H B (sg s) := by
  have : IsProbabilityMeasure (randomRow H) := rowProb H
  let μ := ((randomRow H).map Prod.fst).map Prod.fst
  have he := (hg.2 {sg s} (measurableSet_singleton _)).symm.trans
    ((given H B hB).2 _ (measurableSet_singleton _))
  have hm : 0 < μ {sg s} := by
    unfold μ
    rw [Measure.map_apply measurable_fst (measurableSet_singleton _),
      Measure.map_apply measurable_fst (measurable_fst (measurableSet_singleton _))]
    simp only [randomRow,smul_apply,sum_apply,smul_eq_mul]
    refine pos_iff_ne_zero.mpr (mul_ne_zero (massPos p).1.ne' (ne_of_gt ?_))
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun i =>
      Measure.dirac (draw H i) (Prod.fst ⁻¹' (Prod.fst ⁻¹' {sg s}))) (fun _ _ => zero_le) (mem_univ s))
    rw [Measure.dirac_apply_of_mem (by exact rfl)]
    exact zero_lt_one
  rw [Measure.restrict_singleton,lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac,lintegral_dirac] at he
  exact (ENNReal.mul_right_inj hm.ne' (measure_ne_top μ _)).mp he

lemma exactNull (H : Finset (Fin p)) (j : Fin p) : j ∈ H ↔ mxNull (randomRow H) j := by
  constructor
  · intro hj B hB
    refine ⟨obsG H B,given H B hB,?_⟩
    intro x x' he
    have hh : (∀ i, i ∉ H → x i = 1) ↔ ∀ i, i ∉ H → x' i = 1 :=
      forall_congr' fun i => imp_congr_right fun hi => by rw [he i (fun e => hi (e.symm ▸ hj))]
    simp only [obsG,Set.indicator,Set.mem_preimage,obs,hh,Pi.one_apply]
  · intro h
    by_contra hj
    have hB : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
    obtain ⟨g,hg,he⟩ := h _ hB
    have hh := he (sg ∅) (sg {j}) (fun i hi => by simp [sg,hi])
    rw [observable hB hg,observable hB hg] at hh
    have h0 : obs H (sg ∅) = 0 := (drawObs H ∅).mpr (empty_subset _)
    have h1 : obs H (sg {j}) ≠ 0 := fun h => hj (((drawObs H {j}).mp h) (mem_singleton_self _))
    simp [obsG,Set.indicator,h0,h1] at hh

noncomputable def realize (w : Fin p → ℝ) (d : MxData 1 p) (j : Fin p) :=
  w j * ((d 0).1.1 j - (d 0).1.2 j) / 2

lemma mReal (w : Fin p → ℝ) : Measurable (realize w) := by
  apply measurable_pi_iff.mpr
  intro j
  have h : Measurable (fun d : MxData 1 p => d 0) := measurable_pi_apply _
  exact (measurable_const.mul (((measurable_pi_apply j).comp h.fst.fst).sub
    ((measurable_pi_apply j).comp h.fst.snd))).div measurable_const

lemma antiReal (w : Fin p → ℝ) : mxAnti (realize w) := by
  intro s d j
  by_cases h : j ∈ s <;> simp [realize,mxCols,mxRowSwap,mxSwap,h]; ring

lemma realizeFlip (w : Fin p → ℝ) (s H : Finset (Fin p)) :
    realize w (fun _ => draw H s) = flip34 s w := by
  ext j
  by_cases h : j ∈ s <;> simp [realize,draw,sg,h,flip34] <;> ring

def obsZero := {y : Fin 1 → ℝ | y 0 = 0}

lemma mZero : MeasurableSet obsZero :=
  measurableSet_eq_fun (measurable_pi_apply (0:Fin 1)) measurable_const

lemma finiteAvg (H : Finset (Fin p)) (F : MxRow p → ℝ) (hf : Measurable F) :
    (∫ d in mxY ⁻¹' obsZero, F (d 0) ∂(mxSample 1 (fun _ => randomRow H))) =
    (mass p).toReal * ∑ s ∈ H.powerset, F (draw H s) := by
  have : IsProbabilityMeasure (randomRow H) := rowProb H
  let G := {r : MxRow p | r.2 = 0}.indicator F
  have hG : Measurable G := hf.indicator (measurable_snd (measurableSet_singleton _))
  rw [←integral_indicator (mxY_meas mZero)]
  have he : (mxY ⁻¹' obsZero).indicator (fun d : MxData 1 p => F (d 0)) = fun d => G (d 0) := by
    ext d; by_cases hd : (d 0).2 = 0 <;> simp [G,Set.indicator,obsZero,mxY,hd]
  rw [he]
  let P : Fin 1 → Measure (MxRow p) := fun _ => randomRow H
  have hr := measurePreserving_eval P 0
  have hh : (∫ d, G (d 0) ∂(mxSample 1 P)) = ∫ r, G r ∂(randomRow H) := by
    have h := integral_map (μ:=Measure.pi P) hr.measurable.aemeasurable hG.aestronglyMeasurable
    rw [hr.map_eq] at h
    exact h.symm
  rw [hh,randomRow,integral_smul_measure,
    integral_finsetSum_measure (fun s _ => integrable_dirac (by simp))]
  have hs : H.powerset = univ.filter (fun s => s ⊆ H) := by ext; simp
  rw [hs,sum_filter,smul_eq_mul]
  congr 1
  refine sum_congr rfl (fun s _ => ?_)
  rw [integral_dirac]
  simp [G,Set.indicator,drawObs]

lemma signBound (hc : Audit.A11169.claim_1) (H : Finset (Fin p))
    (w : Fin p → ℝ) (hq : 0 < q) (b : Bool) :
    ∑ s ∈ H.powerset, knockFDP b H q (flip34 s w) ≤ ∑ _s ∈ H.powerset, q := by
  have h : IsProbabilityMeasure (randomRow H) := rowProb H
  let P : Fin 1 → Measure (MxRow p) := fun _ => randomRow H
  have ho := hc 1 p P (realize w) H q (fun _ => exRow H) (fun _ => exactNull H)
    (mReal w) (antiReal w) hq
  have hb : mxControl P (realize w) H q b := by
    cases b
    · exact ho.1
    · exact ho.2
  have hh := hb.2.2 obsZero mZero
  let F : MxRow p → ℝ := fun r => knockFDP b H q (realize w (fun _ => r))
  have hf : Measurable F := (mFDP b H q).comp
    ((mReal w).comp (measurable_pi_iff.mpr fun _ => measurable_id))
  have h1 := finiteAvg H F hf
  have h2 := finiteAvg H (fun _ => q) measurable_const
  change (∫ d in mxY ⁻¹' obsZero, F (d 0) ∂(mxSample 1 (fun _ => randomRow H))) ≤
    (∫ _d in mxY ⁻¹' obsZero, q ∂(mxSample 1 (fun _ => randomRow H))) at hh
  rw [h1,h2] at hh
  simp only [F,realizeFlip] at hh
  exact le_of_mul_le_mul_left hh (ENNReal.toReal_pos (massPos p).1.ne' (massPos p).2)

lemma orbitRisk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : Ω → Fin p → ℝ} (hc : Audit.A11169.claim_1) (hW : Measurable W)
    (hf : ∀ s : Finset (Fin p), s ⊆ H → IdentDistrib W (fun d => flip34 s (W d)) μ μ)
    (hq : 0 < q) (b : Bool) :
    (∫ d, knockFDP b H q (W d) ∂μ) ≤ q * μ.real Set.univ := by
  let F := knockFDP b H q
  let G := fun (s : Finset (Fin p)) d => F (flip34 s (W d))
  have hi : Integrable (fun d => F (W d)) μ := intFDP hW b H hq
  have hg (s) (hs : s ∈ H.powerset) : Integrable (G s) μ :=
    ((hf s (mem_powerset.mp hs)).comp (mFDP b H q)).integrable_snd hi
  have hm : 0 < (H.powerset.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr H.powerset_nonempty
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = ∑ _s ∈ H.powerset, ∫ d, F (W d) ∂μ := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ s ∈ H.powerset, ∫ d, G s d ∂μ := sum_congr rfl (fun s hs =>
      ((hf s (mem_powerset.mp hs)).comp (mFDP b H q)).integral_eq)
    _ = ∫ d, ∑ s ∈ H.powerset, G s d ∂μ := (integral_finsetSum H.powerset hg).symm
    _ ≤ ∫ _d : Ω, ∑ _s ∈ H.powerset, q ∂μ :=
      integral_mono (integrable_finsetSum _ hg) (integrable_const _) fun d => signBound hc H (W d) hq b
    _ = _ := by rw [integral_const,sum_const,nsmul_eq_mul,smul_eq_mul]; ring

lemma intoSymmetry (hc : Audit.A11169.claim_1) : Audit.A11169s1.claim_1 := by
  intro p H Ω R _ _ P _ Y W _ hW hf q hq _ B hB
  by_cases h0 : q = 0
  · subst q
    have he (w : Fin p → ℝ) : select34 w 0 1 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨t,ht,_⟩ := (mem_filter.mp hj).2
      have : (0:ℝ) ≤ (neg34 w t).card := by positivity
      linarith [ht.2.2.2]
    simp [ordinary34,he,modified34]
  have hp := lt_of_le_of_ne hq (Ne.symm h0)
  constructor
  · simpa only [sameLoss H hp,Bool.false_eq_true,ite_false,Measure.real,Measure.restrict_apply_univ]
      using orbitRisk hc hW (hf B hB) hp false
  · simpa only [sameLoss H hp,ite_true,Measure.real,Measure.restrict_apply_univ]
      using orbitRisk hc hW (hf B hB) hp true

lemma smallCase.{u,v} (hc : Audit.A11169s1.claim_1.{u,v}) : Audit.A11169s1.claim_1.{0,0} := by
  intro p H Ω R _ _ P hP Y W hY hW hf q hq hq' B hB
  let e : Ω ≃ᵐ ULift.{u} Ω := MeasurableEquiv.ulift.symm
  let r : R ≃ᵐ ULift.{v} R := MeasurableEquiv.ulift.symm
  let V := W ∘ e.symm
  let U := r ∘ Y ∘ e.symm
  have hV : Measurable V := hW.comp e.symm.measurable
  have hU : Measurable U := r.measurable.comp (hY.comp e.symm.measurable)
  have he (A : Set (ULift.{v} R)) : e ⁻¹' (U ⁻¹' A) = Y ⁻¹' (r ⁻¹' A) := by
    ext; simp [U]
  have hf' (A : Set (ULift.{v} R)) (hA : MeasurableSet A) (s : Finset (Fin p)) (hs : s ⊆ H) :
      IdentDistrib V (fun d => flip34 s (V d)) ((P.map e).restrict (U ⁻¹' A))
        ((P.map e).restrict (U ⁻¹' A)) := by
    have h := hf _ (r.measurable hA) s hs
    have hf0 : Measurable (flip34 s) := by
      apply measurable_pi_iff.mpr
      intro i
      by_cases hi : i ∈ s
      · simp only [flip34,hi,ite_true]
        exact (measurable_pi_apply (X:=fun _ : Fin p => ℝ) i).neg
      simpa only [flip34,hi,ite_false] using (measurable_pi_apply (X:=fun _ : Fin p => ℝ) i)
    have hu' : Measurable (fun d => flip34 s (V d)) := hf0.comp hV
    refine ⟨hV.aemeasurable,hu'.aemeasurable,?_⟩
    rw [e.measurableEmbedding.restrict_map,he,Measure.map_map hV e.measurable,
      Measure.map_map hu' e.measurable]
    simpa only [V,Function.comp_def,e.symm_apply_apply] using h.map_eq
  have : IsProbabilityMeasure (P.map e) := ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have h := hc p H _ _ (P.map e) U V hU hV hf' q hq hq' (r.symm ⁻¹' B) (r.symm.measurable hB)
  rw [setIntegral_map_equiv,setIntegral_map_equiv,Measure.real,Measure.map_apply e.measurable
    (hU (r.symm.measurable hB)),he] at h
  simpa only [V,Function.comp_apply,e.symm_apply_apply,r.symm_apply_apply,Set.preimage_preimage,
    MeasurableEquiv.symm_comp_self,Set.preimage_id_eq,Measure.real] using h

theorem solution : Audit.A11169.claim_1 ↔ Audit.A11169s1.claim_1 :=
  ⟨intoSymmetry,fun h => fromSymmetry (smallCase h)⟩

end Sub.S11276
