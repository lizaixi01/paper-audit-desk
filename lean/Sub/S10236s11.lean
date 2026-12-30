import Mathlib
import Audit.A10236
import Audit.A10236s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s11

open MeasureTheory ProbabilityTheory Matrix Audit.A10236 Audit.A10236s11
open scoped ENNReal Matrix

private noncomputable def poly11 {n : ℕ} (e : Col n) : Polynomial ℝ :=
  ∏ i, (Polynomial.X - Polynomial.C (e i))

private theorem sort11 {n : ℕ} (e : Col n) (he : Monotone e) :
    (poly11 e).roots.sort (· ≤ ·) = List.ofFn e := by
  have rt : (poly11 e).roots = Multiset.map e Finset.univ.val := by
    rw [poly11,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [rt, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
  exact he.sortedLE_ofFn

private theorem uniq11 {n : ℕ} {e f : Col n} (he : Monotone e) (hf : Monotone f)
    (h : poly11 e = poly11 f) : e = f := by
  apply List.ofFn_injective
  rw [← sort11 e he, ← sort11 f hf,h]

private theorem nth11 {n : ℕ} (M : Design n n) (e : Col n) (he : Monotone e)
    (hp : M.charpoly = poly11 e) (k : Fin n) :
    nthEigenvalue M k = e k := by
  unfold nthEigenvalue
  have seteq : {x : ℝ | ∃ f : Fin n → ℝ, Monotone f ∧ M.charpoly = poly11 f ∧ x = f k} =
      {e k} := by
    ext x
    constructor
    · rintro ⟨f,hf,hc,rfl⟩
      rw [uniq11 hf he (hc.symm.trans hp)]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨e,he,hp,rfl⟩
  exact congrArg sInf seteq |>.trans (csInf_singleton _)

private theorem measured11 {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (M : Ω → Design n n) (e : Ω → Col n) (he : ∀ w, Monotone (e w))
    (hp : ∀ w, (M w).charpoly = poly11 (e w))
    (hm : ∀ t : ℝ, Measurable (fun w => ((Matrix.scalar _ t) - M w).det)) :
    Measurable e := by
  let K := {z : Col n | Monotone z}
  have mk : MeasurableSet K := by
    have eq : K = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≤ j, {z : Col n | z i ≤ z j} := by
      ext z
      simp only [Set.mem_iInter,Set.mem_ofPred_eq,K]
      exact ⟨fun hz i j hij => hz hij,fun hz i j hij => hz i j hij⟩
    rw [eq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  have : StandardBorelSpace K := mk.standardBorel
  let F : K → ℕ → ℝ := fun x k => (poly11 x.val).eval k
  have mf : Measurable F := by
    apply Measurable.of_eval
    intro k
    simp only [F,poly11,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.measurable_fun_prod _ (fun j _ =>
      measurable_const.sub ((measurable_pi_apply j).comp measurable_subtype_coe))
  have hf : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply uniq11 x.property y.property
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨k,rfl⟩
    exact congrFun h k
  let g : Ω → K := fun w => ⟨e w,he w⟩
  have mg : Measurable g := by
    apply (mf.measurableEmbedding hf).measurable_comp_iff.mp
    apply Measurable.of_eval
    intro k
    change Measurable (fun w => (poly11 (e w)).eval (k:ℝ))
    simp_rw [← hp, Matrix.eval_charpoly]
    exact hm k
  exact measurable_subtype_coe.comp mg

private noncomputable def gram11 {n p : ℕ} (Z : Design n p) : Design n n :=
  (p:ℝ)⁻¹ • (Z * Zᵀ)

private theorem grampos11 {n p : ℕ} (Z : Design n p) : (gram11 Z).PosSemidef := by
  unfold gram11
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_self_mul_conjTranspose Z).smul (by positivity)

private noncomputable def order11 (n : ℕ) : Equiv.Perm (Fin n) :=
  (Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))

private noncomputable def values11 {n p : ℕ} (Z : Design n p) : Col n :=
  (grampos11 Z).isHermitian.eigenvalues ∘ order11 n

private theorem increasing11 {n p : ℕ} (Z : Design n p) : Monotone (values11 Z) := by
  intro i j h
  unfold values11 order11
  simp only [Function.comp_apply,IsHermitian.eigenvalues,Equiv.trans_apply,
    Equiv.symm_apply_apply]
  exact (grampos11 Z).isHermitian.eigenvalues₀_antitone
    ((Fin.cast_le_cast (Fintype.card_fin n).symm).mpr (Fin.rev_le_rev.mpr h))

private theorem positive11 {n p : ℕ} (Z : Design n p) (i : Fin n) :
    0 ≤ values11 Z i := (grampos11 Z).eigenvalues_nonneg _

private theorem char11 {n p : ℕ} (Z : Design n p) :
    (gram11 Z).charpoly = poly11 (values11 Z) := by
  rw [(grampos11 Z).isHermitian.charpoly_eq,poly11]
  exact (Fintype.prod_equiv (order11 n) _ _ (fun i => by simp [values11])).symm

private theorem diagonalize11 {n p : ℕ} (Z : Design n p) :
    ∃ U : Design n n, orth U ∧ gram11 Z = Uᵀ * diagonal (values11 Z) * U := by
  let h := (grampos11 Z).isHermitian
  let W := h.eigenvectorUnitary.val
  have left : Wᵀ * W = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have right : W * Wᵀ = 1 := by
    simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self h.eigenvectorUnitary
  let e := order11 n
  let V := W.submatrix id e
  refine ⟨Vᵀ,?_,?_⟩
  · unfold orth V
    rw [transpose_transpose,transpose_submatrix,submatrix_mul_equiv _ _ id e id, right,submatrix_id_id]
    refine ⟨rfl,?_⟩
    refine (submatrix_mul_equiv Wᵀ W e (Equiv.refl _) e).trans ?_
    rw [left,submatrix_one_equiv]
  · have de : diagonal (values11 Z) = (diagonal h.eigenvalues).submatrix e e :=
      (submatrix_diagonal _ _ e.injective).symm
    unfold V
    rw [transpose_transpose,transpose_submatrix,de,submatrix_mul_equiv _ _ id e e,
      submatrix_mul_equiv _ _ id e id,submatrix_id_id]
    simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using h.spectral_theorem

private theorem measurable11 {Ω : Type} [MeasurableSpace Ω] {n p : ℕ}
    {Z : Ω → Design n p} (hm : ∀ i j, Measurable (fun w => Z w i j)) :
    Measurable (fun w => values11 (Z w)) := by
  refine measured11 (fun w => gram11 (Z w)) _ (fun w => increasing11 _) (fun w => char11 _) ?_
  intro t
  let rep := fun (x : Fin n → Fin p → ℝ) => (Matrix.of x : Design n p)
  have ct : Continuous rep := continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have cv : Continuous (fun x => (Matrix.scalar _ t - gram11 (rep x)).det) :=
    ((continuous_const (y := Matrix.scalar (Fin n) t)).sub
      ((continuous_const (y := (p:ℝ)⁻¹)).smul (ct.matrix_mul ct.matrix_transpose))).matrix_det
  exact cv.measurable.comp (Measurable.of_eval fun i => Measurable.of_eval (hm i))

private theorem total11 {n p : ℕ} (Z : Design n p) :
    (∑ i, values11 Z i) = (p:ℝ)⁻¹ * ∑ i, ∑ j, (Z i j)^2 := by
  have tt := (grampos11 Z).isHermitian.trace_eq_sum_eigenvalues
  have he : (∑ i, values11 Z i) = (gram11 Z).trace := by
    rw [tt]
    exact Fintype.sum_equiv (order11 n) _ _ fun i => by simp [values11]
  rw [he,gram11,Matrix.trace_smul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,Matrix.transpose_apply,
    smul_eq_mul,sq]

private theorem root11 {Ω : Type} [MeasurableSpace Ω] {n p : ℕ}
    {Z : Ω → Design n p} {μ : Measure Ω} (hz : normalArray μ Z)
    (hm : ∀ i j, Measurable (fun w => Z w i j)) :
    rootSpectrum μ Z (fun w i => Real.sqrt (values11 (Z w) i)) := by
  have : IsProbabilityMeasure μ := hz.1
  have ms : Measurable (fun w i => Real.sqrt (values11 (Z w) i)) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp (measurable11 hm)).sqrt
  have integrable (i : Fin n) (j : Fin p) : Integrable (fun w => Z w i j ^ 2) μ := by
    have h := hz.2.1 i j
    have hh : MemLp id 2 (μ.map (fun w => Z w i j)) := by
      rw [h.map_eq]
      exact memLp_id_gaussianReal' _ (by norm_num)
    exact ((memLp_map_measure_iff measurable_id.aestronglyMeasurable h.aemeasurable).mp hh).integrable_sq
  have ig : Integrable (fun w => ∑ i, values11 (Z w) i) μ := by
    simp_rw [total11]
    exact (integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => integrable i j))).const_mul _
  refine ⟨ms,?_,Filter.Eventually.of_forall fun w => ?_⟩
  · intro k
    apply (ig.add (integrable_const (1:ℝ))).mono'
      ((measurable_pi_apply k).comp ms).aestronglyMeasurable
    filter_upwards with w
    change ‖Real.sqrt (values11 (Z w) k)‖ ≤ (∑ i, values11 (Z w) i) + 1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := Finset.single_le_sum (f := fun i => values11 (Z w) i)
      (fun i _ => positive11 (Z w) i) (Finset.mem_univ k)
    have h0 := positive11 (Z w) k
    refine le_trans ?_ (add_le_add_left h 1)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (values11 (Z w) k)]⟩
  · refine ⟨fun i j hij => Real.sqrt_le_sqrt (increasing11 (Z w) hij),
        fun i => Real.sqrt_nonneg _,?_⟩
    simp only [Real.sq_sqrt (positive11 _ _)]
    exact diagonalize11 _

private theorem same11 {Ω : Type} [MeasurableSpace Ω] {n p : ℕ}
    {Z : Ω → Design n p} {μ : Measure Ω} {s : Ω → Col n} (hs : rootSpectrum μ Z s) (i : Fin n) :
    (fun w => s w i) =ᵐ[μ] (fun w => Real.sqrt (nthEigenvalue (gram11 (Z w)) i)) := by
  filter_upwards [hs.2.2] with w hw
  obtain ⟨inc,nn,U,orthU,mat⟩ := hw
  let d : Col n := fun k => (s w k)^2
  have de : Monotone d := fun a b h => pow_le_pow_left₀ (nn a) (inc h) _
  have hc : (gram11 (Z w)).charpoly = poly11 d := by
    change gram11 (Z w) = Uᵀ * diagonal d * U at mat
    rw [mat,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,orthU.2,Matrix.one_mul,
      Matrix.charpoly_diagonal]
    rfl
  rw [nth11 _ d de hc]
  exact (Real.sqrt_sq (nn i)).symm

private theorem normal11 : stdNormal = realNormal := by
  unfold stdNormal realNormal
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1
  funext x
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]

private theorem matrix11 {n p : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → Design n p)
    (mz : ∀ i j, Measurable (fun w => Z w i j)) :
    isStdGaussianMatrix P Z ↔ normalArray P Z := by
  let F := fun w (a : Fin n × Fin p) => Z w a.1 a.2
  let R := fun _ : Fin n × Fin p => realNormal
  have : IsProbabilityMeasure realNormal := by unfold realNormal;infer_instance
  have mf : Measurable F := Measurable.of_eval fun a => mz _ _
  have pre (A : Fin n × Fin p → Set ℝ) :
      F ⁻¹' Set.univ.pi A = {w | ∀ i j, Z w i j ∈ A (i,j)} := by
    ext w
    simp [F]
  constructor
  · intro h
    have law : P.map F = Measure.pi R := by
      refine (Measure.pi_eq fun A hA => ?_).symm
      rw [Measure.map_apply mf (.univ_pi hA),pre,Fintype.prod_prod_type]
      simpa only [normal11] using h.2 (fun i j => A (i,j)) (fun i j => hA (i,j))
    have eq (a : Fin n × Fin p) : P.map (fun w => F w a) = realNormal := by
      change P.map (Function.eval a ∘ F) = realNormal
      rw [← Measure.map_map (measurable_pi_apply a) mf,law,(measurePreserving_eval R a).map_eq]
    refine ⟨inferInstance,fun i j => ⟨(mz i j).aemeasurable,eq (i,j)⟩,?_⟩
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun a : Fin n × Fin p => (mz a.1 a.2).aemeasurable (μ:=P))).mpr
    refine law.trans ?_
    congr 1
    funext a
    exact (eq a).symm
  · intro h
    have law : P.map F = Measure.pi R := by
      refine (h.2.2.map_fun_eq_pi_map (fun a : Fin n × Fin p => (mz a.1 a.2).aemeasurable (μ:=P))).trans ?_
      congr 1
      funext a
      exact (h.2.1 a.1 a.2).map_eq
    refine ⟨mz,?_⟩
    intro s hs
    let A := fun a : Fin n × Fin p => s a.1 a.2
    have z := Measure.map_apply (μ:=P) mf (MeasurableSet.univ_pi (t:=A) (fun a => hs _ _))
    rw [law,Measure.pi_pi,pre,Fintype.prod_prod_type] at z
    simpa only [normal11] using z.symm

private theorem replace11 {n p : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Design n p) (hz : normalArray μ Z) :
    ∃ T : Ω → Design n p, (∀ i j, Measurable (fun w => T w i j)) ∧ normalArray μ T ∧
      Z =ᵐ[μ] T := by
  let T : Ω → Design n p := fun w => Matrix.of fun i j =>
    (hz.2.1 i j).aemeasurable.mk (fun u => Z u i j) w
  have eq (i j) : (fun w => Z w i j) =ᵐ[μ] (fun w => T w i j) :=
    (hz.2.1 i j).aemeasurable.ae_eq_mk
  refine ⟨T,fun i j => (hz.2.1 i j).aemeasurable.measurable_mk,
    ⟨hz.1,fun i j => (hz.2.1 i j).congr (eq i j).symm,?_⟩,?_⟩
  · exact iIndepFun.congr (fun a : Fin n × Fin p => eq a.1 a.2) hz.2.2
  · have hh : ∀ᵐ w ∂μ, ∀ i j, Z w i j = T w i j :=
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (eq i))
    exact hh.mono fun _ h => Matrix.ext h

private theorem mid11 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x y : Ω → ℝ} (h : x =ᵐ[μ] y) (m : ℝ) :
    medianOf μ x m ↔ isMedian μ y m := by
  have l : μ {w | x w ≤ m} = μ {w | y w ≤ m} := by
    apply measure_congr
    filter_upwards [h] with w hw
    simp [hw]
  have r : μ {w | m ≤ x w} = μ {w | m ≤ y w} := by
    apply measure_congr
    filter_upwards [h] with w hw
    simp [hw]
  simp only [medianOf, isMedian, Measure.real, l,r,
    ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]

private theorem tail11 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x y : Ω → ℝ} (h : x =ᵐ[μ] y)
    {C : ℝ} (hc : 0 < C) (p : ℕ) (m r : ℝ) :
    μ.real {w | |x w - m| > r} ≤ C * Real.exp (-(p:ℝ) * r^2 / C) ↔
    μ {w | r < |y w - m|} ≤ ENNReal.ofReal (C * Real.exp (-((p:ℝ) * r^2 / C))) := by
  have eq : μ {w | |x w - m| > r} = μ {w | r < |y w - m|} := by
    apply measure_congr
    filter_upwards [h] with w hw
    simp [hw]
  rw [Measure.real,eq,neg_mul,neg_div,ENNReal.le_ofReal_iff_toReal_le
    (measure_ne_top _ _) (by positivity)]

theorem solution : Audit.A10236.claim_11 ↔ Audit.A10236s11.claim_1 := by
  constructor
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    intro n p hn hp Ω m P pr Z hz k
    have hz' := (matrix11 P Z hz.1).mp hz
    let s : Ω → Col n := fun w i => Real.sqrt (values11 (Z w) i)
    have hs : rootSpectrum P Z s := root11 hz' hz.1
    have eq := same11 hs k
    have b := h Ω P n p hn hp Z s hz' hs k
    constructor
    · intro r hr
      apply (tail11 eq hc p _ _).mp
      erw [← integral_congr_ae eq]
      exact (b r hr).1
    · intro a ha r hr
      exact (tail11 eq hc p a r).mp ((b r hr).2 a ((mid11 eq a).mpr ha))
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    intro Ω m μ n p hn hp Z s hz hs k r hr
    have : IsProbabilityMeasure μ := hz.1
    obtain ⟨T,mt,ht,he⟩ := replace11 μ Z hz
    have ht' := (matrix11 μ T mt).mpr ht
    have b := @h n p hn hp Ω m μ hz.1 T ht' k
    have eq : (fun w => s w k) =ᵐ[μ] (fun w => Real.sqrt (nthEigenvalue (gram11 (T w)) k)) := by
      refine (same11 hs k).trans ?_
      filter_upwards [he] with w hw
      rw [hw]
    constructor
    · apply (tail11 eq hc p _ _).mpr
      rw [integral_congr_ae eq]
      exact b.1 r hr
    · intro a ha
      exact (tail11 eq hc p a r).mpr (b.2 a ((mid11 eq a).mp ha) r hr)

end Sub.S10236s11
