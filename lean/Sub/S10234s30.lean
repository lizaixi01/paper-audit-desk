import Mathlib
import Audit.A10234
import Audit.A10234s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s30

private lemma inner_eq_innerProd {p : ℕ} (x t : Audit.A10234.Vec p) :
    inner ℝ x t = Audit.A10234s30.innerProd t.ofLp x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold Audit.A10234s30.innerProd dotProduct
  apply Finset.sum_congr rfl
  intro i _; simp [mul_comm]

private lemma norm_eq_euclNorm {p : ℕ} (x : Audit.A10234.Vec p) :
    ‖x‖ = Audit.A10234s30.euclNorm x.ofLp := by
  rw [EuclideanSpace.norm_eq]
  unfold Audit.A10234s30.euclNorm
  congr 1; apply Finset.sum_congr rfl; intro i _; simp [Real.norm_eq_abs, sq_abs]

private lemma cont_ph {p : ℕ} (t : Audit.A10234.Vec p) :
    Continuous (fun x : Audit.A10234.Vec p => Audit.A10234.ph x t) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_id.inner continuous_const)))

private lemma cont_cf_s30 {p : ℕ} (u : Fin p → ℝ) :
    Continuous (fun x : Fin p → ℝ =>
      Complex.exp (((Audit.A10234s30.innerProd u x : ℝ) : ℂ) * Complex.I)) := by
  unfold Audit.A10234s30.innerProd; fun_prop

private lemma cont_jc_s30 {p : ℕ} (u v : Fin p → ℝ) :
    Continuous (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      Complex.exp ((((Audit.A10234s30.innerProd u x.1 + Audit.A10234s30.innerProd v x.2 : ℝ) : ℂ) * Complex.I))) := by
  unfold Audit.A10234s30.innerProd; fun_prop

private lemma charFun_eq_fc {p : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (t : Audit.A10234.Vec p) :
    Audit.A10234s30.charFun μ (fun ω => (X ω).ofLp) t.ofLp = Audit.A10234.fc μ X t := by
  unfold Audit.A10234s30.charFun Audit.A10234.fc
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change Complex.exp (((Audit.A10234s30.innerProd t.ofLp (X ω).ofLp : ℝ) : ℂ) * Complex.I) =
    Complex.exp (Complex.I * ((inner ℝ (X ω) t : ℝ) : ℂ))
  rw [inner_eq_innerProd, mul_comm]

private lemma jointChar_eq_joint {p : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X Y : Ω → Audit.A10234.Vec p) (t s : Audit.A10234.Vec p) :
    Audit.A10234s30.jointChar μ (fun ω => (X ω).ofLp) (fun ω => (Y ω).ofLp) t.ofLp s.ofLp =
      Audit.A10234.joint μ X Y (t, s) := by
  unfold Audit.A10234s30.jointChar Audit.A10234.joint
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change Complex.exp ((((Audit.A10234s30.innerProd t.ofLp (X ω).ofLp +
        Audit.A10234s30.innerProd s.ofLp (Y ω).ofLp : ℝ) : ℂ) * Complex.I)) =
    Complex.exp (Complex.I * ((inner ℝ (X ω) t : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((inner ℝ (Y ω) s : ℝ) : ℂ))
  rw [← Complex.exp_add, inner_eq_innerProd, inner_eq_innerProd]
  congr 1; push_cast; ring

private lemma fc_map_eq {p : ℕ} {Ω : Type*} {Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : MeasureTheory.Measure Ω) (f : Ω → Ω') (hf : Measurable f)
    (X : Ω' → Audit.A10234.Vec p) (hX : Measurable X) (t : Audit.A10234.Vec p) :
    Audit.A10234.fc (μ.map f) X t =
      Audit.A10234s30.charFun μ (fun ω => (X (f ω)).ofLp) t.ofLp := by
  unfold Audit.A10234.fc Audit.A10234s30.charFun
  have hm : Measurable (fun z : Ω' => Audit.A10234.ph (X z) t) := (cont_ph t).measurable.comp hX
  rw [MeasureTheory.integral_map hf.aemeasurable hm.aestronglyMeasurable]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change Complex.exp (Complex.I * ((inner ℝ (X (f ω)) t : ℝ) : ℂ)) =
    Complex.exp (((Audit.A10234s30.innerProd t.ofLp (X (f ω)).ofLp : ℝ) : ℂ) * Complex.I)
  rw [inner_eq_innerProd, mul_comm]

private lemma joint_map_eq {p : ℕ} {Ω : Type*} {Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : MeasureTheory.Measure Ω) (f : Ω → Ω') (hf : Measurable f)
    (X Y : Ω' → Audit.A10234.Vec p) (hX : Measurable X) (hY : Measurable Y)
    (t s : Audit.A10234.Vec p) :
    Audit.A10234.joint (μ.map f) X Y (t, s) =
      Audit.A10234s30.jointChar μ (fun ω => (X (f ω)).ofLp) (fun ω => (Y (f ω)).ofLp) t.ofLp s.ofLp := by
  unfold Audit.A10234.joint Audit.A10234s30.jointChar
  have hm : Measurable (fun z : Ω' => Audit.A10234.ph (X z) t * Audit.A10234.ph (Y z) s) :=
    ((cont_ph t).measurable.comp hX).mul ((cont_ph s).measurable.comp hY)
  rw [MeasureTheory.integral_map hf.aemeasurable hm.aestronglyMeasurable]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change Complex.exp (Complex.I * ((inner ℝ (X (f ω)) t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ (Y (f ω)) s : ℝ) : ℂ)) =
    Complex.exp ((((Audit.A10234s30.innerProd t.ofLp (X (f ω)).ofLp +
        Audit.A10234s30.innerProd s.ofLp (Y (f ω)).ofLp : ℝ) : ℂ) * Complex.I))
  rw [← Complex.exp_add, inner_eq_innerProd, inner_eq_innerProd]
  congr 1; push_cast; ring

private lemma cf_s30_map {p : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : MeasureTheory.Measure Ω) (f : Ω → Ω') (hf : Measurable f)
    (G : Ω' → Fin p → ℝ) (hG : Measurable G) (u : Fin p → ℝ) :
    Audit.A10234s30.charFun (μ.map f) G u = Audit.A10234s30.charFun μ (fun ω => G (f ω)) u := by
  unfold Audit.A10234s30.charFun
  exact MeasureTheory.integral_map hf.aemeasurable ((cont_cf_s30 u).measurable.comp hG).aestronglyMeasurable

private lemma jc_s30_map {p : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : MeasureTheory.Measure Ω) (f : Ω → Ω') (hf : Measurable f)
    (G H : Ω' → Fin p → ℝ) (hG : Measurable G) (hH : Measurable H) (u v : Fin p → ℝ) :
    Audit.A10234s30.jointChar (μ.map f) G H u v =
      Audit.A10234s30.jointChar μ (fun ω => G (f ω)) (fun ω => H (f ω)) u v := by
  unfold Audit.A10234s30.jointChar
  exact MeasureTheory.integral_map hf.aemeasurable ((cont_jc_s30 u v).measurable.comp (hG.prodMk hH)).aestronglyMeasurable

theorem solution : Audit.A10234.claim_30 ↔ Audit.A10234s30.claim_1 := by
  have hm1 : ∀ p, Measurable (fun x : Audit.A10234.Vec p => x.ofLp) := fun p =>
    (EuclideanSpace.equiv (Fin p) ℝ).continuous.measurable
  have hm2 : ∀ p, Measurable (fun x : Fin p → ℝ => (WithLp.toLp 2 x : Audit.A10234.Vec p)) := fun p =>
    (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.measurable
  constructor
  · intro h p hp Ω _ μ hμ X Y hX hY hIX hIY hind t s
    have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ⟩
    haveI := hprob
    let Xv : Ω → Audit.A10234.Vec p := fun ω => WithLp.toLp 2 (X ω)
    let Yv : Ω → Audit.A10234.Vec p := fun ω => WithLp.toLp 2 (Y ω)
    let tv : Audit.A10234.Vec p := WithLp.toLp 2 t
    let sv : Audit.A10234.Vec p := WithLp.toLp 2 s
    have hXv : Measurable Xv := (hm2 p).comp hX
    have hYv : Measurable Yv := (hm2 p).comp hY
    have hXY : Measurable (fun ω => (Xv ω, Yv ω)) := hXv.prodMk hYv
    let ν := μ.map (fun ω => (Xv ω, Yv ω))
    have hν : MeasureTheory.IsProbabilityMeasure ν :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr hprob
    haveI := hν
    have hIX' : MeasureTheory.Integrable Prod.fst ν := by
      rw [MeasureTheory.integrable_map_measure measurable_fst.aestronglyMeasurable hXY.aemeasurable]
      change MeasureTheory.Integrable Xv μ
      rw [← MeasureTheory.integrable_norm_iff hXv.aestronglyMeasurable]
      simpa [norm_eq_euclNorm] using hIX
    have hIY' : MeasureTheory.Integrable Prod.snd ν := by
      rw [MeasureTheory.integrable_map_measure measurable_snd.aestronglyMeasurable hXY.aemeasurable]
      change MeasureTheory.Integrable Yv μ
      rw [← MeasureTheory.integrable_norm_iff hYv.aestronglyMeasurable]
      simpa [norm_eq_euclNorm] using hIY
    have hind' : ProbabilityTheory.IndepFun Prod.fst Prod.snd ν := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
      have hfst : ν.map Prod.fst = μ.map Xv := MeasureTheory.Measure.map_map measurable_fst hXY
      have hsnd : ν.map Prod.snd = μ.map Yv := MeasureTheory.Measure.map_map measurable_snd hXY
      rw [show (fun ω : Audit.A10234.Pairs p p => (ω.1, ω.2)) = id from rfl,
        MeasureTheory.Measure.map_id, hfst, hsnd]
      exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hXv.aemeasurable hYv.aemeasurable).mp
        (hind.comp (hm2 p) (hm2 p))
    have hres := h p hp (Audit.A10234.Pairs p p) ν hν Prod.fst Prod.snd
      measurable_fst measurable_snd hIX' hIY' hind' tv sv
    dsimp only at hres ⊢
    unfold Audit.A10234.gap at hres
    rw [fc_map_eq μ _ hXY Prod.fst measurable_fst, fc_map_eq μ _ hXY Prod.fst measurable_fst,
      fc_map_eq μ _ hXY Prod.fst measurable_fst, fc_map_eq μ _ hXY Prod.snd measurable_snd,
      fc_map_eq μ _ hXY Prod.snd measurable_snd, fc_map_eq μ _ hXY Prod.snd measurable_snd,
      fc_map_eq μ _ hXY (Prod.fst + Prod.snd) (measurable_fst.add measurable_snd),
      fc_map_eq μ _ hXY (Prod.fst + Prod.snd) (measurable_fst.add measurable_snd),
      joint_map_eq μ _ hXY Prod.fst Prod.fst measurable_fst measurable_fst,
      joint_map_eq μ _ hXY Prod.snd Prod.snd measurable_snd measurable_snd,
      joint_map_eq μ _ hXY (Prod.fst + Prod.snd) (Prod.fst + Prod.snd)
        (measurable_fst.add measurable_snd) (measurable_fst.add measurable_snd)] at hres
    have hx_o : (fun ω => (Xv ω, Yv ω).1.ofLp) = X := rfl
    have hy_o : (fun ω => (Xv ω, Yv ω).2.ofLp) = Y := rfl
    have hxy_o : (fun ω => (Xv ω + Yv ω).ofLp) = Audit.A10234s30.addVectors X Y := rfl
    have hxy_p : (fun ω => ((Prod.fst + Prod.snd : Audit.A10234.Pairs p p → Audit.A10234.Vec p) (Xv ω, Yv ω)).ofLp) = Audit.A10234s30.addVectors X Y := rfl
    have htv_o : tv.ofLp = t := rfl
    have hsv_o : sv.ofLp = s := rfl
    have hts_o : (tv + sv).ofLp = Audit.A10234s30.sumVec t s := rfl
    rw [hx_o, hy_o, hxy_p, htv_o, hsv_o, hts_o] at hres
    have hj_self : ∀ (G : Ω → Fin p → ℝ),
        Audit.A10234s30.jointChar μ G G t s =
          Audit.A10234s30.charFun μ G (Audit.A10234s30.sumVec t s) := fun G => by
      unfold Audit.A10234s30.jointChar Audit.A10234s30.charFun
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      have hsum : Audit.A10234s30.innerProd t (G ω) + Audit.A10234s30.innerProd s (G ω) =
          Audit.A10234s30.innerProd (Audit.A10234s30.sumVec t s) (G ω) := by
        unfold Audit.A10234s30.innerProd Audit.A10234s30.sumVec
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      dsimp only
      rw [hsum]
    refine ⟨hres.1, ?_, ?_, ?_⟩
    · rw [← hres.1, hres.2.1]
    · ring
    · rw [hj_self X, hj_self Y]
  · intro h p hp Ω _ μ hμ X Y hX hY hIX hIY hind t s
    let hBaseMS : MeasurableSpace ((Fin p → ℝ) × (Fin p → ℝ)) := Prod.instMeasurableSpace
    let hLiftMS : MeasurableSpace (ULift ((Fin p → ℝ) × (Fin p → ℝ))) :=
      @MeasurableSpace.comap (ULift ((Fin p → ℝ) × (Fin p → ℝ))) ((Fin p → ℝ) × (Fin p → ℝ)) ULift.down hBaseMS
    let f : Ω → ULift ((Fin p → ℝ) × (Fin p → ℝ)) := fun ω => ULift.up ((X ω).ofLp, (Y ω).ofLp)
    have hXY : Measurable (fun ω => ((X ω).ofLp, (Y ω).ofLp)) := ((hm1 p).comp hX).prodMk ((hm1 p).comp hY)
    have hf : Measurable f := by
      rw [measurable_iff_comap_le]
      rw [show hLiftMS = MeasurableSpace.comap ULift.down hBaseMS from rfl, MeasurableSpace.comap_comp]
      exact hXY.comap_le
    let ν := μ.map f
    have hν_prob : MeasureTheory.IsProbabilityMeasure ν :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hμ
    have hν : ν Set.univ = 1 := hν_prob.measure_univ
    have hdown : Measurable (ULift.down : ULift ((Fin p → ℝ) × (Fin p → ℝ)) → (Fin p → ℝ) × (Fin p → ℝ)) :=
      comap_measurable (m := hBaseMS) ULift.down
    let X' : ULift ((Fin p → ℝ) × (Fin p → ℝ)) → Fin p → ℝ := fun z => z.down.1
    let Y' : ULift ((Fin p → ℝ) × (Fin p → ℝ)) → Fin p → ℝ := fun z => z.down.2
    have hX' : Measurable X' := measurable_fst.comp hdown
    have hY' : Measurable Y' := measurable_snd.comp hdown
    have hIX' : MeasureTheory.Integrable (fun z => Audit.A10234s30.euclNorm (X' z)) ν := by
      have hc : Continuous (fun x : Fin p → ℝ => Audit.A10234s30.euclNorm x) := by
        unfold Audit.A10234s30.euclNorm; fun_prop
      have hm : Measurable (fun z => Audit.A10234s30.euclNorm (X' z)) := hc.measurable.comp hX'
      exact (MeasureTheory.integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mpr
        (by
          have heq : (fun ω => Audit.A10234s30.euclNorm (X' (f ω))) = fun ω => ‖X ω‖ := by
            ext ω; exact (norm_eq_euclNorm (X ω)).symm
          exact (MeasureTheory.integrable_congr (Filter.Eventually.of_forall (congrFun heq))).mpr hIX.norm)
    have hIY' : MeasureTheory.Integrable (fun z => Audit.A10234s30.euclNorm (Y' z)) ν := by
      have hc : Continuous (fun x : Fin p → ℝ => Audit.A10234s30.euclNorm x) := by
        unfold Audit.A10234s30.euclNorm; fun_prop
      have hm : Measurable (fun z => Audit.A10234s30.euclNorm (Y' z)) := hc.measurable.comp hY'
      exact (MeasureTheory.integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mpr
        (by
          have heq : (fun ω => Audit.A10234s30.euclNorm (Y' (f ω))) = fun ω => ‖Y ω‖ := by
            ext ω; exact (norm_eq_euclNorm (Y ω)).symm
          exact (MeasureTheory.integrable_congr (Filter.Eventually.of_forall (congrFun heq))).mpr hIY.norm)
    have hind' : ProbabilityTheory.IndepFun X' Y' ν := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hY'.aemeasurable]
      have h1 : ν.map (fun z => (X' z, Y' z)) = μ.map (fun ω => ((X ω).ofLp, (Y ω).ofLp)) := by
        rw [MeasureTheory.Measure.map_map (hX'.prodMk hY') hf]; rfl
      have h2 : ν.map X' = μ.map (fun ω => (X ω).ofLp) := by
        rw [MeasureTheory.Measure.map_map hX' hf]; rfl
      have h3 : ν.map Y' = μ.map (fun ω => (Y ω).ofLp) := by
        rw [MeasureTheory.Measure.map_map hY' hf]; rfl
      rw [h1, h2, h3]
      exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        ((hm1 p).comp hX).aemeasurable ((hm1 p).comp hY).aemeasurable).mp (hind.comp (hm1 p) (hm1 p))
    have hres := h p hp ν hν X' Y' hX' hY' hIX' hIY' hind' t.ofLp s.ofLp
    dsimp only at hres ⊢
    rw [cf_s30_map μ f hf X' hX', cf_s30_map μ f hf X' hX', cf_s30_map μ f hf X' hX',
      cf_s30_map μ f hf Y' hY', cf_s30_map μ f hf Y' hY', cf_s30_map μ f hf Y' hY',
      cf_s30_map μ f hf (Audit.A10234s30.addVectors X' Y') (hX'.add hY'),
      cf_s30_map μ f hf (Audit.A10234s30.addVectors X' Y') (hX'.add hY'),
      jc_s30_map μ f hf X' X' hX' hX', jc_s30_map μ f hf Y' Y' hY' hY',
      jc_s30_map μ f hf (Audit.A10234s30.addVectors X' Y') (Audit.A10234s30.addVectors X' Y')
        (hX'.add hY') (hX'.add hY')] at hres
    have h1 : (fun ω => X' (f ω)) = fun ω => (X ω).ofLp := rfl
    have h2 : (fun ω => Y' (f ω)) = fun ω => (Y ω).ofLp := rfl
    have h3 : (fun ω => Audit.A10234s30.addVectors X' Y' (f ω)) = fun ω => ((X + Y) ω).ofLp := rfl
    have h4 : Audit.A10234s30.sumVec t.ofLp s.ofLp = (t + s).ofLp := rfl
    rw [h1, h2, h3, h4] at hres
    have hcf_add : ∀ u : Audit.A10234.Vec p,
        Audit.A10234s30.charFun μ (fun ω => ((X + Y) ω).ofLp) u.ofLp =
          Audit.A10234.fc μ (X + Y) u := fun u => charFun_eq_fc μ (X + Y) u
    rw [charFun_eq_fc μ X t, charFun_eq_fc μ X s, charFun_eq_fc μ X (t + s),
      charFun_eq_fc μ Y t, charFun_eq_fc μ Y s, charFun_eq_fc μ Y (t + s),
      jointChar_eq_joint μ X X t s, jointChar_eq_joint μ Y Y t s,
      jointChar_eq_joint μ (X + Y) (X + Y) t s] at hres
    refine ⟨?_, ?_, ?_⟩
    · unfold Audit.A10234.gap
      have ha := hres.1
      change Audit.A10234.joint μ (X + Y) (X + Y) (t, s) -
          Audit.A10234.fc μ X (t + s) * Audit.A10234.fc μ Y (t + s) =
        Audit.A10234.joint μ (X + Y) (X + Y) (t, s) -
          Audit.A10234s30.charFun μ (fun ω => ((X + Y) ω).ofLp) t.ofLp *
          Audit.A10234s30.charFun μ (fun ω => ((X + Y) ω).ofLp) s.ofLp at ha
      rw [hcf_add t, hcf_add s] at ha
      exact ha
    · rw [hres.1, hres.2.1]
    · rw [hres.1, hres.2.1, hres.2.2.1, hres.2.2.2]

end Sub.S10234s30
