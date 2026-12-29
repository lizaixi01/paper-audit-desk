import Mathlib
import Audit.A6048

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10998

open Audit.A6048 Audit.A6048.KakeyaRestrictionReadback MeasureTheory Filter
open scoped ENNReal BigOperators Classical Topology RealInnerProductSpace

noncomputable def cvCell (d : ℕ) (δ : ℝ) (i : ℕ) : Set (Space d) :=
  disjointed (fun n => Metric.ball (TopologicalSpace.denseSeq (Space d) n) (δ/2)) i

noncomputable def cvCut {d : ℕ} (δ : ℝ) (T : Tube d) (μ : Measure (Space d)) (N : ℕ) (x : Space d) : ℝ :=
  ∑ i : Fin N, convolvedTube T δ (μ.restrict (cvCell d δ i.val)) x

noncomputable def cvShift {d : ℕ} (T : Tube d) (i : ℕ) : Tube d :=
  { T with center := (1/2:ℝ) • (T.center + TopologicalSpace.denseSeq (Space d) i) }

noncomputable def cvSum {d : ℕ} (T : List (Tube d × ℝ)) (δ : ℝ) (x : Space d) : ℝ :=
  (T.map (fun t => t.2 * indicator t.1 δ x)).sum

noncomputable def cwRep {d : ℕ} (T : List (Tube d × ℝ)) (m : Fin T.length → ℕ) : List (Tube d) :=
  (List.ofFn fun i => List.replicate (m i) (T.get i).1).flatten

theorem cwRepLen {d : ℕ} (T : List (Tube d × ℝ)) (m : Fin T.length → ℕ) :
    ((cwRep T m).length : ℝ) = ∑ i, (m i : ℝ) := by
  simp [cwRep,List.sum_ofFn,Nat.cast_sum]

theorem cwRepMem {d : ℕ} (T : List (Tube d × ℝ)) (m : Fin T.length → ℕ) {U : Tube d}
    (h : U ∈ cwRep T m) : U ∈ T.map Prod.fst := by
  obtain ⟨l,hl,hu⟩ := List.mem_flatten.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact List.mem_map.mpr ⟨T.get i, List.get_mem _ _, (List.mem_replicate.mp hu).2.symm⟩

theorem cwRepSum {d : ℕ} (T : List (Tube d × ℝ)) (m : Fin T.length → ℕ)
    (δ : ℝ) (x : Space d) :
    ((cwRep T m).map (fun U => indicator U δ x)).sum =
      ∑ i, (m i : ℝ) * indicator (T.get i).1 δ x := by
  simp [cwRep,List.sum_ofFn,nsmul_eq_mul]

theorem cwSumGet {A : Type} (T : List A) (f : A → ℝ) :
    (T.map f).sum = ∑ i : Fin T.length, f (T.get i) := by
  conv_lhs => rw [← List.ofFn_get T]
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

theorem cwMeas {d : ℕ} (T : List (Tube d × ℝ)) (δ : ℝ) : Measurable (cvSum T δ) := by
  unfold cvSum
  simp_rw [cwSumGet]
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_ind _ _)

theorem cwIndicator {d : ℕ} (T : Tube d) (δ : ℝ) (x : Space d) :
    0 ≤ indicator T δ x := by
  unfold indicator
  split <;> norm_num

theorem cwNonneg {d : ℕ} (T : List (Tube d × ℝ)) (δ : ℝ) (x : Space d)
    (h : ∀ t ∈ T, 0 ≤ t.2) : 0 ≤ cvSum T δ x := by
  rw [cvSum,cwSumGet]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h _ (List.get_mem _ i)) (cwIndicator _ _ _)

theorem cwRound {d : ℕ} (T : Fin d → List (Tube d × ℝ))
    (w : ∀ j, Fin (T j).length → ℝ) (hw : ∀ j i, 0 ≤ w j i) :
    ∃ t : ℝ, 0 < t ∧ ∃ m : ∀ j, Fin (T j).length → ℕ,
      ∀ j i, w j i ≤ t * m j i ∧ t * m j i ≤ 2 * w j i := by
  let b (s : Σ j, Fin (T j).length) := if w s.1 s.2 = 0 then 1 else min 1 (w s.1 s.2)
  have hb (s : Σ j, Fin (T j).length) : 0 < b s := by
    unfold b
    split_ifs with h
    · norm_num
    · exact lt_min zero_lt_one (lt_of_le_of_ne (hw s.1 s.2) (Ne.symm h))
  have hb' (s : Σ j, Fin (T j).length) : b s ≤ 1 := by
    unfold b
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  let t := ∏ s, b s
  have ht : 0 < t := Finset.prod_pos fun s _ => hb s
  have htb (s : Σ j, Fin (T j).length) : t ≤ b s := by
    have h := Finset.prod_le_prod_of_subset_of_le_one₀
      (Finset.singleton_subset_iff.2 (Finset.mem_univ s))
      (fun s _ => (hb s).le) (fun s _ _ => hb' s)
    simpa [t] using h
  refine ⟨t, ht, fun j i => ⌈w j i / t⌉₊, ?_⟩
  intro j i
  by_cases h : w j i = 0
  · simp [h]
  · have htw : t ≤ w j i := (htb ⟨j,i⟩).trans (by simp [b, h])
    have hdiv : 0 ≤ w j i / t := div_nonneg (hw j i) ht.le
    have hupper := Nat.ceil_lt_add_one hdiv
    have hmul : t * (⌈w j i / t⌉₊ : ℝ) ≤ w j i + t := by
      have hm := mul_le_mul_of_nonneg_left hupper.le ht.le
      rwa [mul_add, ← mul_div_assoc, mul_comm t (w j i), mul_div_cancel_right₀ _ ht.ne', mul_one] at hm
    have hlower := (div_le_iff₀ ht).1 (Nat.le_ceil (w j i / t))
    exact ⟨by simpa only [mul_comm] using hlower, hmul.trans (by linarith)⟩

theorem cvWeight {d : ℕ} {q : ℝ≥0∞} {α : ℝ} (h : kakeyaEstimate d q α) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ T : Fin d → List (Tube d × ℝ),
        transversal θ (fun j => (T j).map Prod.fst) →
        (∀ j, ∀ t ∈ T j, 0 ≤ t.2) →
        eLpNorm (fun x : Space d => ∏ j, cvSum (T j) δ x) (q / (d : ℝ≥0∞)) volume ≤
          ENNReal.ofReal (C * δ ^ (-α)) *
            ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal)) * ENNReal.ofReal ((T j).map Prod.snd).sum := by
  obtain ⟨θ,C,hθ,hC,ka⟩ := h
  refine ⟨θ,2^d*C,hθ,by positivity,?_⟩
  intro δ hδ hd T hT hw
  let w (j : Fin d) (i : Fin (T j).length) := ((T j).get i).2
  obtain ⟨t,ht,m,hm⟩ := cwRound T w fun j i => hw j _ (List.get_mem _ i)
  let T' (j : Fin d) := cwRep (T j) (m j)
  have tr : transversal θ T' := fun j U hu => hT j U (cwRepMem _ _ hu)
  let g (j : Fin d) (x : Space d) := ((T' j).map fun U => indicator U δ x).sum
  let G (x : Space d) := ∏ j, g j x
  let F (x : Space d) := ∏ j, cvSum (T j) δ x
  let e := δ ^ ((d : ℝ) / q.toReal)
  let a := ENNReal.ofReal (C * δ ^ (-α))
  have he : 0 ≤ e := by positivity
  have hF : Measurable F := Finset.measurable_prod _ fun j _ => cwMeas (T j) δ
  have point (x : Space d) (j : Fin d) : cvSum (T j) δ x ≤ t * g j x := by
    unfold g T'
    rw [cvSum,cwSumGet,cwRepSum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [mul_assoc,w] using
        mul_le_mul_of_nonneg_right (hm j i).1 (cwIndicator ((T j).get i).1 δ x)
  have hpoint (x : Space d) : ‖F x‖ ≤ ‖(t^d • G) x‖ := by
    have nonneg (j : Fin d) := cwNonneg (T j) δ x (hw j)
    rw [Real.norm_of_nonneg (show 0 ≤ F x from Finset.prod_nonneg fun j _ => nonneg j),
      Pi.smul_apply,smul_eq_mul]
    calc
      _ ≤ ∏ j, t * g j x := Finset.prod_le_prod₀ (fun j _ => nonneg j) fun j _ => point x j
      _ = t^d * G x := by simp [G,Finset.prod_mul_distrib]
      _ ≤ _ := Real.le_norm_self _
  have hnorm := eLpNorm_mono (p := q / (d : ℝ≥0∞)) (μ := volume) hF.aestronglyMeasurable hpoint
  rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal (pow_nonneg ht.le _)] at hnorm
  have hcount (j : Fin d) : t * ((T' j).length : ℝ) ≤ 2 * ((T j).map Prod.snd).sum := by
    rw [cwRepLen,cwSumGet,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hm j i).2
  have hprod :
      ENNReal.ofReal (t^d) * (∏ j, ENNReal.ofReal (e * ((T' j).length : ℝ))) ≤
      ENNReal.ofReal ((2 : ℝ)^d) *
        (∏ j, ENNReal.ofReal e * ENNReal.ofReal ((T j).map Prod.snd).sum) := by
    calc
      _ = ∏ j, ENNReal.ofReal (t * (e * ((T' j).length : ℝ))) := by
        simp [ENNReal.ofReal_mul ht.le,Finset.prod_mul_distrib,ENNReal.ofReal_pow ht.le]
      _ ≤ ∏ j, ENNReal.ofReal (2 * (e * ((T j).map Prod.snd).sum)) := by
        apply Finset.prod_le_prod
        intro j _
        apply ENNReal.ofReal_le_ofReal
        rw [mul_left_comm t e,mul_left_comm (2 : ℝ) e]
        exact mul_le_mul_of_nonneg_left (hcount j) he
      _ = _ := by
        simp [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_mul he,
          Finset.prod_mul_distrib,ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ ENNReal.ofReal (t^d) * eLpNorm G (q / (d : ℝ≥0∞)) volume := hnorm
    _ ≤ ENNReal.ofReal (t^d) * (a * (∏ j, ENNReal.ofReal (e * ((T' j).length : ℝ)))) :=
      mul_le_mul_right (ka δ hδ hd T' tr) _
    _ = a * (ENNReal.ofReal (t^d) * (∏ j, ENNReal.ofReal (e * ((T' j).length : ℝ)))) := by ac_rfl
    _ ≤ a * (ENNReal.ofReal ((2 : ℝ)^d) *
        (∏ j, ENNReal.ofReal e * ENNReal.ofReal ((T j).map Prod.snd).sum)) :=
      mul_le_mul_right hprod _
    _ = _ := by
      rw [show (2 : ℝ)^d * C * δ ^ (-α) = 2^d * (C * δ ^ (-α)) by ring,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ d)]
      dsimp [a,e]
      ac_rfl

theorem cgCell (d : ℕ) (δ : ℝ) (i : ℕ) : MeasurableSet (cvCell d δ i) :=
  MeasurableSet.disjointed (fun _ => Metric.isOpen_ball.measurableSet) i

theorem cgShift {d : ℕ} {δ : ℝ} (he : δ ≤ 1) (T : Tube d) (i : ℕ)
    (x y : Space d) (hy : y ∈ cvCell d δ i) (hxy : x-y ∈ tubeSet T δ) :
    (1/2:ℝ) • x ∈ tubeSet (cvShift T i) δ := by
  let a := TopologicalSpace.denseSeq (Space d) i
  have hball : y ∈ Metric.ball a (δ/2) := disjointed_subset
    (fun n => Metric.ball (TopologicalSpace.denseSeq (Space d) n) (δ/2)) i hy
  rw [Metric.mem_ball,dist_eq_norm] at hball
  intro j
  let R : ℝ := if j = T.longAxis then 1/2 else δ/2
  have hw : δ/2 ≤ R := by unfold R; split <;> linarith only [he]
  have h₁ : |⟪T.frame j, x-y-T.center⟫| ≤ R := by rw [← dot_inner]; exact hxy j
  have h₂ : |⟪T.frame j, y-a⟫| ≤ R := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [centered_frame_unit,one_mul]
    exact hball.le.trans hw
  change |dot (T.frame j) ((1/2:ℝ) • x - (1/2:ℝ) • (T.center + a))| ≤ R
  rw [dot_inner,← smul_sub,show x - (T.center + a) = (x-y-T.center)+(y-a) by abel,
    real_inner_smul_right,inner_add_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h₃ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  linarith only [h₃]

theorem cvDom {d : ℕ} (δ : ℝ) (_hd : 0 < δ) (he : δ ≤ 1)
    (T : Tube d) (μ : Measure (Space d)) (hm : μ Set.univ ≠ ∞) (N : ℕ) (x : Space d) :
    cvCut δ T μ N x ≤ ∑ i : Fin N, (μ (cvCell d δ i.val)).toReal *
      indicator (cvShift T i.val) δ ((1/2:ℝ) • x) := by
  unfold cvCut
  refine Finset.sum_le_sum fun i _ => ?_
  let A := cvCell d δ i.val
  let c := indicator (cvShift T i.val) δ ((1/2:ℝ) • x)
  have hc : 0 ≤ c := by unfold c indicator; split <;> simp
  have hf : μ A ≠ ∞ := ne_top_of_le_ne_top hm (measure_mono (Set.subset_univ _))
  have h : (∫⁻ y, ENNReal.ofReal (indicator T δ (x-y)) ∂μ.restrict A) ≤
      ∫⁻ _y, ENNReal.ofReal c ∂μ.restrict A := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) (cgCell d δ i.val)] with y hy
    apply ENNReal.ofReal_le_ofReal
    by_cases hxy : x-y ∈ tubeSet T δ
    · simp only [c, indicator, hxy, cgShift he T i.val x y hy hxy, ↓reduceIte, le_refl]
    · simpa [indicator,hxy] using hc
  rw [lintegral_const,Measure.restrict_apply_univ] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_comm c] at h'
  exact h'

theorem cvMass {d : ℕ} (δ : ℝ) (_hd : 0 < δ) (μ : Measure (Space d)) (hm : μ Set.univ ≠ ∞) (N : ℕ) :
    (∑ i : Fin N, (μ (cvCell d δ i.val)).toReal) ≤ (μ Set.univ).toReal := by
  let C (i : Fin N) := cvCell d δ i.val
  have hfin (i : Fin N) : μ (C i) ≠ ∞ :=
    ne_top_of_le_ne_top hm (measure_mono (Set.subset_univ _))
  have hdj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    exact disjoint_disjointed (fun n => Metric.ball (TopologicalSpace.denseSeq (Space d) n) (δ/2))
      (Fin.val_injective.ne hij)
  have heq := measure_iUnion (μ := μ) hdj (fun i => cgCell d δ i.val)
  rw [tsum_fintype] at heq
  have h := ENNReal.toReal_mono hm (measure_mono (Set.subset_univ (⋃ i, C i)))
  rw [heq, ENNReal.toReal_sum (fun i _ => hfin i)] at h
  exact h

theorem clTube {d : ℕ} (δ : ℝ) (T : Tube d) (μ : Measure (Space d))
    (hm : μ Set.univ ≠ ∞) (N : ℕ) : Measurable (cvCut δ T μ N) := by
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hm⟩
  unfold cvCut
  apply Finset.measurable_sum
  intro i _
  unfold convolvedTube
  apply Measurable.ennreal_toReal
  apply Measurable.lintegral_prod_right
  exact ((measurable_ind T δ).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

theorem clMeas {d : ℕ} (δ : ℝ) (T : Fin d → List (Tube d × Measure (Space d)))
    (hm : ∀ j, ∀ t ∈ T j, t.2 Set.univ ≠ ∞) (N : ℕ) :
    Measurable (fun x : Space d => ∏ j, ((T j).map fun t => cvCut δ t.1 t.2 N x).sum) := by
  have hlist (L : List (Tube d × Measure (Space d))) (hL : ∀ t ∈ L, t.2 Set.univ ≠ ∞) :
      Measurable (fun x => (L.map fun t => cvCut δ t.1 t.2 N x).sum) := by
    induction L with
    | nil => simp [measurable_const]
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (clTube δ t.1 t.2 (hL t (by simp)) N).add (ih (fun u hu => hL u (by simp [hu])))
  exact Finset.measurable_prod _ (fun j _ => hlist (T j) (hm j))

theorem clPoint {d : ℕ} (δ : ℝ) (hd : 0 < δ) (T : Tube d) (μ : Measure (Space d))
    (hm : μ Set.univ ≠ ∞) (x : Space d) :
    Tendsto (fun N => cvCut δ T μ N x) atTop (𝓝 (convolvedTube T δ μ x)) := by
  let g := fun y => ENNReal.ofReal (indicator T δ (x-y))
  let a := fun i => ∫⁻ y in cvCell d δ i, g y ∂μ
  have hcell : (⋃ i, cvCell d δ i) = Set.univ := by
    unfold cvCell
    rw [iUnion_disjointed]
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq (Space d))
      y (δ/2) (by positivity)
    exact Set.mem_iUnion.mpr ⟨n,Metric.mem_ball.mpr hn⟩
  have he : (∫⁻ y, g y ∂μ) = ∑' i, a i := by
    let balls := fun n => Metric.ball (TopologicalSpace.denseSeq (Space d) n) (δ/2)
    have hm' : ∀ i, MeasurableSet (cvCell d δ i) :=
      MeasurableSet.disjointed (f := balls) (fun _ => Metric.isOpen_ball.measurableSet)
    have hu := lintegral_iUnion (μ := μ) (s := cvCell d δ) hm' (disjoint_disjointed balls) g
    rw [hcell, setLIntegral_univ] at hu
    exact hu
  have hfin : ∑' i, a i ≠ ∞ := by
    rw [← he]
    apply ne_top_of_le_ne_top hm
    calc
      _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro y
        by_cases h : x-y ∈ tubeSet T δ <;> simp [g,indicator,h]
      _ = _ := by rw [lintegral_const, one_mul]
  have hsum := (ENNReal.hasSum_toReal hfin).tendsto_sum_nat
  have hN (N : ℕ) : cvCut δ T μ N x = ∑ i ∈ Finset.range N, (a i).toReal :=
    Fin.sum_univ_eq_sum_range (fun i => (a i).toReal) N
  simp_rw [hN]
  change Tendsto _ _ (𝓝 (∫⁻ y, g y ∂μ).toReal)
  rw [he, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
  exact hsum

theorem cvLimit {d : ℕ} (δ : ℝ) (hd : 0 < δ) (T : Fin d → List (Tube d × Measure (Space d)))
    (hm : ∀ j, ∀ t ∈ T j, t.2 Set.univ ≠ ∞) (p B : ℝ≥0∞)
    (h : ∀ N : ℕ, eLpNorm (fun x : Space d => ∏ j, ((T j).map fun t => cvCut δ t.1 t.2 N x).sum)
      p volume ≤ B) :
    eLpNorm (fun x : Space d => ∏ j, ((T j).map fun t => convolvedTube t.1 δ t.2 x).sum)
      p volume ≤ B := by
  let f := fun N (x : Space d) => ∏ j, ((T j).map fun t => cvCut δ t.1 t.2 N x).sum
  let g := fun x : Space d => ∏ j, ((T j).map fun t => convolvedTube t.1 δ t.2 x).sum
  have hf : ∀ n, Measurable (f n) := clMeas δ T hm
  have hlist (x : Space d) (L : List (Tube d × Measure (Space d)))
      (hL : ∀ t ∈ L, t.2 Set.univ ≠ ∞) :
      Tendsto (fun N => (L.map fun t => cvCut δ t.1 t.2 N x).sum)
        atTop (𝓝 (L.map fun t => convolvedTube t.1 δ t.2 x).sum) := by
    induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (clPoint δ hd t.1 t.2 (hL t (by simp)) x).add (ih (fun u hu => hL u (by simp [hu])))
  have hlim (x : Space d) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
    tendsto_finsetProd _ (fun j _ => hlist x (T j) (hm j))
  have hg : Measurable g := measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) (μ := volume) (f := f)
    (fun n => (hf n).aestronglyMeasurable) g hg.aestronglyMeasurable
    (Eventually.of_forall hlim)).trans
      (liminf_le_of_frequently_le (Eventually.of_forall h).frequently)

noncomputable def cvPack {d : ℕ} (δ : ℝ) (N : ℕ) (T : List (Tube d × Measure (Space d))) :
    List (Tube d × ℝ) :=
  T.flatMap fun t => List.ofFn fun i : Fin N => (cvShift t.1 i.val, (t.2 (cvCell d δ i.val)).toReal)

theorem cvPackInfo {d : ℕ} (δ : ℝ) (N : ℕ) (T : List (Tube d × Measure (Space d))) :
    ∀ t ∈ cvPack δ N T, 0 ≤ t.2 ∧ ∃ u ∈ T, t.1.frame t.1.longAxis = u.1.frame u.1.longAxis := by
  intro t h
  obtain ⟨u,hu,e⟩ := List.mem_flatMap.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
  exact ⟨ENNReal.toReal_nonneg, u,hu,rfl⟩

theorem cvPackMass {d : ℕ} (δ : ℝ) (hd : 0 < δ) (N : ℕ)
    (T : List (Tube d × Measure (Space d))) (hm : ∀ t ∈ T, t.2 Set.univ ≠ ∞) :
    ENNReal.ofReal ((cvPack δ N T).map Prod.snd).sum ≤ (T.map (fun t => t.2 Set.univ)).sum := by
  induction T with
  | nil => simp [cvPack]
  | cons t T ih =>
    have ht := hm t (by simp)
    specialize ih (fun u h => hm u (List.mem_cons_of_mem _ h))
    simp only [cvPack,List.flatMap_cons,List.map_append,List.sum_append,List.map_ofFn,
      List.sum_ofFn, Function.comp_apply,List.map_cons,List.sum_cons]
    apply le_trans ENNReal.ofReal_add_le
    refine add_le_add ?_ ih
    exact (ENNReal.ofReal_le_ofReal (cvMass δ hd t.2 ht N)).trans (ENNReal.ofReal_toReal ht).le

theorem cvPackDom {d : ℕ} (δ : ℝ) (hd : 0 < δ) (he : δ ≤ 1) (N : ℕ)
    (T : List (Tube d × Measure (Space d))) (hm : ∀ t ∈ T, t.2 Set.univ ≠ ∞)
    (x : Space d) :
    ((T.map fun t => cvCut δ t.1 t.2 N x).sum) ≤ cvSum (cvPack δ N T) δ ((1/2:ℝ) • x) := by
  induction T with
  | nil => simp [cvPack,cvSum]
  | cons t T ih =>
    simp only [cvSum,cvPack,List.flatMap_cons,List.map_append,List.sum_append,List.map_ofFn,
      List.sum_ofFn,Function.comp_apply,List.map_cons,List.sum_cons]
    exact add_le_add (cvDom δ hd he _ _ (hm t (by simp)) N x)
      (ih (fun u h => hm u (List.mem_cons_of_mem _ h)))

theorem cvCutPos {d : ℕ} (δ : ℝ) (N : ℕ) (x : Space d) (T : List (Tube d × Measure (Space d))) :
    0 ≤ (T.map fun t => cvCut δ t.1 t.2 N x).sum := by
  apply List.sum_nonneg
  intro y h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem cvBack {d : ℕ} {q : ℝ≥0∞} {α : ℝ} (h : convolvedKakeyaEstimate d q α false) :
    kakeyaEstimate d q α := by
  obtain ⟨θ,C,hθ,hC,h⟩ := h
  refine ⟨θ,C,hθ,hC,?_⟩
  intro δ hd he T ht
  let V (t : Tube d) := (t, Measure.dirac (0:Space d))
  have k (t : Tube d) (x : Space d) : convolvedTube t δ (Measure.dirac 0) x = indicator t δ x := by
    rw [convolvedTube,lintegral_dirac,sub_zero,ENNReal.toReal_ofReal]
    unfold indicator
    split <;> norm_num
  specialize h δ hd he (fun i => (T i).map V) (by simpa [V,Function.comp_def] using ht)
    (by simp [V]) (by simp)
  simpa [V,Function.comp_def,k,ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)] using h

theorem cvForward {d : ℕ} {q : ℝ≥0∞} {α : ℝ} (h0 : q ≠ 0) (h : kakeyaEstimate d q α) :
    convolvedKakeyaEstimate d q α false := by
  obtain ⟨θ,C,hθ,hC,w⟩ := cvWeight h
  let p := q/(d:ℝ≥0∞)
  let c := (1/2:ℝ)^(-(d:ℝ)/p.toReal)
  have hc : 0 < c := by unfold c; positivity
  have hp : p ≠ 0 := (ENNReal.div_pos h0 (ENNReal.natCast_ne_top _)).ne'
  refine ⟨θ,c*C,hθ,mul_pos hc hC,?_⟩
  intro δ hd he T ht hm _
  apply cvLimit δ hd T hm
  intro N
  let U := fun j => cvPack δ N (T j)
  let F := fun x : Space d => ∏ j, cvSum (U j) δ x
  have hu : transversal θ (fun j => (U j).map Prod.fst) := by
    intro j t h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨z,hz,e⟩ := (cvPackInfo δ N (T j) v hv).2
    rw [e]
    exact ht j z.1 (List.mem_map_of_mem hz)
  have hf : Measurable F :=
    Finset.measurable_prod _ fun i _ => cwMeas (U i) δ
  have wt := w δ hd he U hu (fun j _ hv => (cvPackInfo δ N (T j) _ hv).1)
  apply le_trans (b := eLpNorm (fun x : Space d => F ((1/2:ℝ) • x)) p volume)
  · apply eLpNorm_mono_real (clMeas δ T hm N).aestronglyMeasurable
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun j _ => cvCutPos δ N x (T j))]
    exact Finset.prod_le_prod₀ (fun j _ => cvCutPos δ N x (T j))
      (fun j _ => cvPackDom δ hd he N (T j) (hm j) x)
  · rw [widthOne_scale_norm hp F hf (by norm_num : (0:ℝ)<1/2),
      ENNReal.ofReal_rpow_of_pos (by norm_num : (0:ℝ)<1/2),mul_assoc c,ENNReal.ofReal_mul hc.le,
      mul_assoc]
    refine mul_le_mul_right ?_ _
    apply wt.trans
    refine mul_le_mul_right (Finset.prod_le_prod fun j _ => ?_) _
    exact mul_le_mul_right (cvPackMass δ hd N (T j) (hm j)) _

theorem prove_claim_33 : claim_33 := by
  intro d hd q hq α _
  have hp : (0 : ℝ≥0∞) < d := Nat.cast_pos.mpr (by omega)
  exact ⟨cvForward (lt_of_lt_of_le (ENNReal.div_pos hp.ne' (ENNReal.natCast_ne_top _)) hq).ne',cvBack⟩

end Sub.S10998
