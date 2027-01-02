import Mathlib
import Audit.A10234
import Audit.A10234s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s32

open scoped ComplexConjugate

private lemma charFun_eq_fc {p : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) (t : Audit.A10234.Vec p) :
    Audit.A10234s32.charFun μ X t = Audit.A10234.fc μ X t := by
  unfold Audit.A10234s32.charFun Audit.A10234.fc
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change Complex.exp (Complex.I * ((inner ℝ t (X ω) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (X ω) t : ℝ) : ℂ))
  rw [real_inner_comm]

private lemma empZeta_eq_obs {p q n : ℕ}
    (s : Fin n → Audit.A10234.Pairs p q) (z : Audit.A10234.Pairs p q) :
    Audit.A10234s32.empZeta n (fun k (f : Fin n → Audit.A10234.Pairs p q) => (f k).1)
        (fun k (f : Fin n → Audit.A10234.Pairs p q) => (f k).2) z.1 z.2 s =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Audit.A10234.eXi (fun k => (s k).1) (fun k => (s k).2) z := by
  unfold Audit.A10234s32.empZeta Audit.A10234s32.empXi
    Audit.A10234s32.empJointChar Audit.A10234s32.empChar
    Audit.A10234.eXi Audit.A10234.ca Audit.A10234.ph
  congr 1
  have h1 :
      (∑ k : Fin n, Complex.exp (Complex.I * (((inner ℝ z.1 (s k).1 + inner ℝ z.2 (s k).2 : ℝ) : ℂ)))) =
      (∑ k : Fin n, Complex.exp (Complex.I * (inner ℝ (s k).1 z.1 : ℂ)) *
        Complex.exp (Complex.I * (inner ℝ (s k).2 z.2 : ℂ))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_add, real_inner_comm z.1 (s k).1, real_inner_comm z.2 (s k).2]
    push_cast; ring_nf
  have h2 :
      (∑ k : Fin n, Complex.exp (Complex.I * ((inner ℝ z.1 (s k).1 : ℝ) : ℂ))) =
      (∑ k : Fin n, Complex.exp (Complex.I * (inner ℝ (s k).1 z.1 : ℂ))) :=
    Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  have h3 :
      (∑ k : Fin n, Complex.exp (Complex.I * ((inner ℝ z.2 (s k).2 : ℝ) : ℂ))) =
      (∑ k : Fin n, Complex.exp (Complex.I * (inner ℝ (s k).2 z.2 : ℂ))) :=
    Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  rw [h1, h2, h3]
  ring

private lemma map_pi_of_iIndep {p q n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure (Audit.A10234.Pairs p q)) [MeasureTheory.IsProbabilityMeasure ν]
    (W : Fin n → Ω → Audit.A10234.Pairs p q)
    (hWm : ∀ k, Measurable (W k))
    (hWind : ProbabilityTheory.iIndepFun W μ)
    (hWmap : ∀ k, μ.map (W k) = ν) :
    μ.map (fun ω (k : Fin n) => W k ω) = MeasureTheory.Measure.pi (fun _ : Fin n => ν) := by
  haveI : ∀ k, MeasureTheory.IsProbabilityMeasure (μ.map (W k)) := fun k =>
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff (hWm k).aemeasurable).mpr inferInstance
  have h := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun k => (hWm k).aemeasurable)).mp hWind
  simpa [hWmap] using h

private lemma cont_ph {d : ℕ} (t : Audit.A10234.Vec d) :
    Continuous (fun x : Audit.A10234.Vec d => Audit.A10234.ph x t) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_id.inner continuous_const)))

private lemma cont_empZeta {p q n : ℕ} (z : Audit.A10234.Pairs p q) :
    Continuous (fun s : Fin n → Audit.A10234.Pairs p q =>
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Audit.A10234.eXi (fun k => (s k).1) (fun k => (s k).2) z) := by
  unfold Audit.A10234.eXi Audit.A10234.ca Audit.A10234.ph
  fun_prop

theorem solution : Audit.A10234.claim_32 ↔ Audit.A10234s32.claim_1 := by
  constructor
  · intro h p q n hp hq hn Ω _ μ hμ X Y Xs Ys hX hY hXs hYs hind hIndXY hmapX hmapY hmapXY hIX hIY t t' s s'
    have hXYm : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
    let μXY := μ.map (fun ω => (X ω, Y ω))
    have hμXY : MeasureTheory.IsProbabilityMeasure μXY :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hXYm.aemeasurable).mpr hμ
    haveI := hμXY
    have hIX' : MeasureTheory.Integrable Prod.fst μXY := by
      rw [MeasureTheory.integrable_map_measure measurable_fst.aestronglyMeasurable hXYm.aemeasurable]
      change MeasureTheory.Integrable X μ
      rw [← MeasureTheory.integrable_norm_iff hX.aestronglyMeasurable]
      exact hIX
    have hIY' : MeasureTheory.Integrable Prod.snd μXY := by
      rw [MeasureTheory.integrable_map_measure measurable_snd.aestronglyMeasurable hXYm.aemeasurable]
      change MeasureTheory.Integrable Y μ
      rw [← MeasureTheory.integrable_norm_iff hY.aestronglyMeasurable]
      exact hIY
    have hind' : ProbabilityTheory.IndepFun Prod.fst Prod.snd μXY := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
      have hfst : μXY.map Prod.fst = μ.map X := MeasureTheory.Measure.map_map measurable_fst hXYm
      have hsnd : μXY.map Prod.snd = μ.map Y := MeasureTheory.Measure.map_map measurable_snd hXYm
      rw [show (fun ω : Audit.A10234.Pairs p q => (ω.1, ω.2)) = id from rfl,
        MeasureTheory.Measure.map_id, hfst, hsnd]
      exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
    let S := ℕ → Audit.A10234.Pairs p q
    let ν : MeasureTheory.Measure S := MeasureTheory.Measure.infinitePi (fun _ : ℕ => μXY)
    have hν_prob : MeasureTheory.IsProbabilityMeasure ν := inferInstance
    let Z : ℕ → S → Audit.A10234.Pairs p q := fun k f => f k
    have hpaired : Audit.A10234.paired μXY Prod.fst Prod.snd ν Z := by
      refine ⟨ProbabilityTheory.iIndepFun_infinitePi (fun _ => measurable_id), fun i => ⟨measurable_pi_apply i, ?_⟩⟩
      simpa [Z, ν, MeasureTheory.Measure.map_id] using
        MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ => μXY) i
    have hres := h p q hp hq (Audit.A10234.Pairs p q) μXY hμXY Prod.fst Prod.snd
      measurable_fst measurable_snd hIX' hIY' hind' S ν hν_prob Z hpaired n hn (t, s) (t', s')
    dsimp only at hres
    let W1 : Ω → Fin n → Audit.A10234.Pairs p q := fun ω k => (Xs k ω, Ys k ω)
    let W2 : S → Fin n → Audit.A10234.Pairs p q := fun f k => f k.val
    have hW1m : Measurable W1 := Measurable.of_eval fun k => (hXs k).prodMk (hYs k)
    have hW2m : Measurable W2 := Measurable.of_eval fun k => measurable_pi_apply k.val
    have hlaw : μ.map W1 = ν.map W2 := by
      have hW2_map : ∀ k : Fin n, ν.map (fun f => f k.val) = μXY := fun k =>
        MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ => μXY) k.val
      rw [map_pi_of_iIndep μ μXY (fun k ω => (Xs k ω, Ys k ω)) (fun k => (hXs k).prodMk (hYs k)) hIndXY hmapXY,
        map_pi_of_iIndep ν μXY (fun k f => f k.val) (fun k => measurable_pi_apply k.val)
          (hpaired.1.precomp Fin.val_injective) hW2_map]
    let F : Audit.A10234.Pairs p q → (Fin n → Audit.A10234.Pairs p q) → ℂ :=
      fun z arr => ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Audit.A10234.eXi (fun k => (arr k).1) (fun k => (arr k).2) z
    have he1 : (∫ ω, Audit.A10234s32.empZeta n Xs Ys t s ω ∂μ) = ∫ f, Audit.A10234.obsProcess Z n (t, s) f ∂ν := by
      have hm1 := MeasureTheory.integral_map (μ := μ) hW1m.aemeasurable (cont_empZeta (n := n) (t, s)).aestronglyMeasurable
      have hm2 := MeasureTheory.integral_map (μ := ν) hW2m.aemeasurable (cont_empZeta (n := n) (t, s)).aestronglyMeasurable
      have hL : (∫ ω, Audit.A10234s32.empZeta n Xs Ys t s ω ∂μ) =
          ∫ ω, ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Audit.A10234.eXi (fun k => (W1 ω k).1) (fun k => (W1 ω k).2) (t, s) ∂μ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by
          have := empZeta_eq_obs (W1 ω) (t, s)
          exact this)
      have hR : (∫ f, Audit.A10234.obsProcess Z n (t, s) f ∂ν) =
          ∫ f, ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Audit.A10234.eXi (fun k => (W2 f k).1) (fun k => (W2 f k).2) (t, s) ∂ν := rfl
      rw [hL, hR, ← hm1, hlaw, hm2]
    have he2 : (∫ ω, Audit.A10234s32.empZeta n Xs Ys t s ω *
        star (Audit.A10234s32.empZeta n Xs Ys t' s' ω) ∂μ) =
        ∫ f, Audit.A10234.obsProcess Z n (t, s) f * conj (Audit.A10234.obsProcess Z n (t', s') f) ∂ν := by
      have hc : Continuous (fun arr => F (t, s) arr * star (F (t', s') arr)) :=
        (cont_empZeta (t, s)).mul (continuous_star.comp (cont_empZeta (t', s')))
      have hm1 := MeasureTheory.integral_map (μ := μ) hW1m.aemeasurable hc.aestronglyMeasurable
      have hm2 := MeasureTheory.integral_map (μ := ν) hW2m.aemeasurable hc.aestronglyMeasurable
      have hL : (∫ ω, Audit.A10234s32.empZeta n Xs Ys t s ω *
          star (Audit.A10234s32.empZeta n Xs Ys t' s' ω) ∂μ) =
          ∫ ω, F (t, s) (W1 ω) * star (F (t', s') (W1 ω)) ∂μ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω =>
          congrArg₂ (fun a b => a * star b)
            (empZeta_eq_obs (W1 ω) (t, s)) (empZeta_eq_obs (W1 ω) (t', s')))
      rw [hL, ← hm1, hlaw, hm2]; rfl
    have he3 : (∫ ω, Complex.normSq (Audit.A10234s32.empZeta n Xs Ys t s ω) ∂μ) =
        ∫ f, ‖Audit.A10234.obsProcess Z n (t, s) f‖ ^ 2 ∂ν := by
      have hc : Continuous (fun arr => ‖F (t, s) arr‖ ^ 2) :=
        ((cont_empZeta (t, s)).norm).pow 2
      have hm1 := MeasureTheory.integral_map (μ := μ) hW1m.aemeasurable hc.aestronglyMeasurable
      have hm2 := MeasureTheory.integral_map (μ := ν) hW2m.aemeasurable hc.aestronglyMeasurable
      have hL : (∫ ω, Complex.normSq (Audit.A10234s32.empZeta n Xs Ys t s ω) ∂μ) =
          ∫ ω, ‖F (t, s) (W1 ω)‖ ^ 2 ∂μ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by
          dsimp only
          rw [Complex.normSq_eq_norm_sq]
          exact congrArg (fun a : ℂ => ‖a‖ ^ 2) (empZeta_eq_obs (W1 ω) (t, s)))
      rw [hL, ← hm1, hlaw, hm2]; rfl
    have hfcX : ∀ r, Audit.A10234s32.charFun μ X r = Audit.A10234.fc μXY Prod.fst r := fun r => by
      unfold Audit.A10234s32.charFun Audit.A10234.fc
      have hm := MeasureTheory.integral_map (μ := μ) hXYm.aemeasurable ((cont_ph r).comp continuous_fst).aestronglyMeasurable
      change _ = ∫ y, ((fun x => Audit.A10234.ph x r) ∘ Prod.fst) y ∂(μ.map (fun ω => (X ω, Y ω)))
      rw [hm]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only [Function.comp_apply, Audit.A10234.ph]
      exact congrArg (fun a : ℝ => Complex.exp (Complex.I * (a : ℂ))) (real_inner_comm (X ω) r)
    have hfcY : ∀ r, Audit.A10234s32.charFun μ Y r = Audit.A10234.fc μXY Prod.snd r := fun r => by
      unfold Audit.A10234s32.charFun Audit.A10234.fc
      have hm := MeasureTheory.integral_map (μ := μ) hXYm.aemeasurable ((cont_ph r).comp continuous_snd).aestronglyMeasurable
      change _ = ∫ y, ((fun x => Audit.A10234.ph x r) ∘ Prod.snd) y ∂(μ.map (fun ω => (X ω, Y ω)))
      rw [hm]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only [Function.comp_apply, Audit.A10234.ph]
      exact congrArg (fun a : ℝ => Complex.exp (Complex.I * (a : ℂ))) (real_inner_comm (Y ω) r)
    rw [he1, he2, he3]
    refine ⟨hres.1, ?_, ?_, ?_⟩
    · rw [hres.2.1]; unfold Audit.A10234s32.charCovR Audit.A10234.procCov
      simp only [hfcX, hfcY]; rfl
    · rw [hres.2.2.1]; simp only [hfcX, hfcY, Complex.normSq_eq_norm_sq]
      ring
    · rw [hres.2.2.1]; exact hres.2.2.2
  · intro h p q hp hq Ω _ μ hμ X Y hX hY hIX hIY hind S _ ν hν Z hpaired n hn z u
    rcases hpaired with ⟨hZind, hZ⟩
    have hXYm : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
    let μXY := μ.map (fun ω => (X ω, Y ω))
    have hμXY : MeasureTheory.IsProbabilityMeasure μXY :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hXYm.aemeasurable).mpr hμ
    haveI := hμXY
    let base := Audit.A10234.Pairs p q × (Fin n → Audit.A10234.Pairs p q)
    let hBaseMS : MeasurableSpace base := Prod.instMeasurableSpace
    letI hLiftMS : MeasurableSpace (ULift base) :=
      @MeasurableSpace.comap (ULift base) base ULift.down hBaseMS
    have hdown : Measurable (ULift.down : ULift base → base) :=
      comap_measurable (m := hBaseMS) ULift.down
    have hup : Measurable (ULift.up : base → ULift base) := by
      rw [measurable_iff_comap_le]
      rw [show hLiftMS = MeasurableSpace.comap ULift.down hBaseMS from rfl, MeasurableSpace.comap_comp]
      change MeasurableSpace.comap id hBaseMS ≤ hBaseMS
      rw [MeasurableSpace.comap_id]
    let Pbase : MeasureTheory.Measure base := μXY.prod (MeasureTheory.Measure.pi (fun _ : Fin n => μXY))
    haveI hPbase_prob : MeasureTheory.IsProbabilityMeasure Pbase := inferInstance
    let P' : MeasureTheory.Measure (ULift base) := Pbase.map ULift.up
    have hP' : MeasureTheory.IsProbabilityMeasure P' :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hup.aemeasurable).mpr hPbase_prob
    haveI := hP'
    let X' : ULift base → Audit.A10234.Vec p := fun w => w.down.1.1
    let Y' : ULift base → Audit.A10234.Vec q := fun w => w.down.1.2
    let Xs' : Fin n → ULift base → Audit.A10234.Vec p := fun k w => (w.down.2 k).1
    let Ys' : Fin n → ULift base → Audit.A10234.Vec q := fun k w => (w.down.2 k).2
    have hX'm : Measurable X' := measurable_fst.comp (measurable_fst.comp hdown)
    have hY'm : Measurable Y' := measurable_snd.comp (measurable_fst.comp hdown)
    have hXs'm : ∀ k, Measurable (Xs' k) := fun k => measurable_fst.comp ((measurable_pi_apply k).comp (measurable_snd.comp hdown))
    have hYs'm : ∀ k, Measurable (Ys' k) := fun k => measurable_snd.comp ((measurable_pi_apply k).comp (measurable_snd.comp hdown))
    have hmap_pair' : P'.map (fun w => (X' w, Y' w)) = μXY := by
      rw [MeasureTheory.Measure.map_map (hX'm.prodMk hY'm) hup]
      change Pbase.map Prod.fst = μXY
      simp [Pbase, MeasureTheory.Measure.map_fst_prod]
    have hmap_X' : P'.map X' = μ.map X := by
      have h1 := congrArg (MeasureTheory.Measure.map Prod.fst) hmap_pair'
      rw [MeasureTheory.Measure.map_map measurable_fst (hX'm.prodMk hY'm),
        MeasureTheory.Measure.map_map measurable_fst hXYm] at h1
      exact h1
    have hmap_Y' : P'.map Y' = μ.map Y := by
      have h1 := congrArg (MeasureTheory.Measure.map Prod.snd) hmap_pair'
      rw [MeasureTheory.Measure.map_map measurable_snd (hX'm.prodMk hY'm),
        MeasureTheory.Measure.map_map measurable_snd hXYm] at h1
      exact h1
    have hind' : ProbabilityTheory.IndepFun X' Y' P' := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX'm.aemeasurable hY'm.aemeasurable,
        hmap_pair', hmap_X', hmap_Y']
      exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
    have hmap_arr' : P'.map (fun w k => (Xs' k w, Ys' k w)) = MeasureTheory.Measure.pi (fun _ : Fin n => μXY) := by
      rw [MeasureTheory.Measure.map_map (Measurable.of_eval fun k => (hXs'm k).prodMk (hYs'm k)) hup]
      change Pbase.map Prod.snd = _
      simp [Pbase, MeasureTheory.Measure.map_snd_prod]
    have hmap_k' : ∀ k, P'.map (fun w => (Xs' k w, Ys' k w)) = μXY := by
      intro k
      have hm := MeasureTheory.Measure.map_map (μ := P') (measurable_pi_apply k)
        (Measurable.of_eval fun j => (hXs'm j).prodMk (hYs'm j))
      rw [hmap_arr'] at hm
      change P'.map ((fun f => f k) ∘ fun c j => (Xs' j c, Ys' j c)) = μXY
      rw [← hm]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => μXY) k).map_eq
    have hmap_Xk' : ∀ k, P'.map (Xs' k) = P'.map X' := by
      intro k
      have h1 := congrArg (MeasureTheory.Measure.map Prod.fst) ((hmap_k' k).trans hmap_pair'.symm)
      rw [MeasureTheory.Measure.map_map measurable_fst ((hXs'm k).prodMk (hYs'm k)),
        MeasureTheory.Measure.map_map measurable_fst (hX'm.prodMk hY'm)] at h1
      exact h1
    have hmap_Yk' : ∀ k, P'.map (Ys' k) = P'.map Y' := by
      intro k
      have h1 := congrArg (MeasureTheory.Measure.map Prod.snd) ((hmap_k' k).trans hmap_pair'.symm)
      rw [MeasureTheory.Measure.map_map measurable_snd ((hXs'm k).prodMk (hYs'm k)),
        MeasureTheory.Measure.map_map measurable_snd (hX'm.prodMk hY'm)] at h1
      exact h1
    have hInd' : ProbabilityTheory.iIndepFun (fun k w => (Xs' k w, Ys' k w)) P' := by
      rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun k => ((hXs'm k).prodMk (hYs'm k)).aemeasurable)]
      simpa [hmap_k'] using hmap_arr'
    have hIX' : MeasureTheory.Integrable (fun w => ‖X' w‖) P' := by
      have h1 := MeasureTheory.integrable_map_measure (μ := P') (f := X') (g := fun x : Audit.A10234.Vec p => ‖x‖)
        continuous_norm.aestronglyMeasurable hX'm.aemeasurable
      have h2 := MeasureTheory.integrable_map_measure (μ := μ) (f := X) (g := fun x : Audit.A10234.Vec p => ‖x‖)
        continuous_norm.aestronglyMeasurable hX.aemeasurable
      exact h1.mp (hmap_X'.symm ▸ h2.mpr hIX.norm)
    have hIY' : MeasureTheory.Integrable (fun w => ‖Y' w‖) P' := by
      have h1 := MeasureTheory.integrable_map_measure (μ := P') (f := Y') (g := fun x : Audit.A10234.Vec q => ‖x‖)
        continuous_norm.aestronglyMeasurable hY'm.aemeasurable
      have h2 := MeasureTheory.integrable_map_measure (μ := μ) (f := Y) (g := fun x : Audit.A10234.Vec q => ‖x‖)
        continuous_norm.aestronglyMeasurable hY.aemeasurable
      exact h1.mp (hmap_Y'.symm ▸ h2.mpr hIY.norm)
    have hres := h p q n hp hq hn (ULift base) P' hP' X' Y' Xs' Ys'
      hX'm hY'm hXs'm hYs'm hind' hInd' hmap_Xk' hmap_Yk' (fun k => (hmap_k' k).trans hmap_pair'.symm)
      hIX' hIY' z.1 u.1 z.2 u.2
    have hlaw : P'.map (fun w k => (Xs' k w, Ys' k w)) = ν.map (fun f (k : Fin n) => Z k.val f) := by
      rw [hmap_arr', map_pi_of_iIndep ν μXY (fun k f => Z k.val f) (fun k => (hZ k.val).1)
        (hZind.precomp Fin.val_injective) (fun k => (hZ k.val).2)]
    let F : Audit.A10234.Pairs p q → (Fin n → Audit.A10234.Pairs p q) → ℂ :=
      fun a arr => ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Audit.A10234.eXi (fun k => (arr k).1) (fun k => (arr k).2) a
    have hW1m : Measurable (fun w k => (Xs' k w, Ys' k w)) := Measurable.of_eval fun k => (hXs'm k).prodMk (hYs'm k)
    have hW2m : Measurable (fun f (k : Fin n) => Z k.val f) := Measurable.of_eval fun k => (hZ k.val).1
    have he1 : (∫ f, Audit.A10234.obsProcess Z n z f ∂ν) =
        ∫ w, Audit.A10234s32.empZeta n Xs' Ys' z.1 z.2 w ∂P' := by
      have hm1 := MeasureTheory.integral_map (μ := P') hW1m.aemeasurable (cont_empZeta (n := n) z).aestronglyMeasurable
      have hm2 := MeasureTheory.integral_map (μ := ν) hW2m.aemeasurable (cont_empZeta (n := n) z).aestronglyMeasurable
      have hR : (∫ w, Audit.A10234s32.empZeta n Xs' Ys' z.1 z.2 w ∂P') =
          ∫ w, F z (fun k => (Xs' k w, Ys' k w)) ∂P' :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => empZeta_eq_obs (fun k => (Xs' k w, Ys' k w)) z)
      rw [hR, ← hm1, hlaw, hm2]; rfl
    have he2 : (∫ f, Audit.A10234.obsProcess Z n z f * conj (Audit.A10234.obsProcess Z n u f) ∂ν) =
        ∫ w, Audit.A10234s32.empZeta n Xs' Ys' z.1 z.2 w * star (Audit.A10234s32.empZeta n Xs' Ys' u.1 u.2 w) ∂P' := by
      have hc : Continuous (fun arr => F z arr * star (F u arr)) :=
        (cont_empZeta z).mul (continuous_star.comp (cont_empZeta u))
      have hm1 := MeasureTheory.integral_map (μ := P') hW1m.aemeasurable hc.aestronglyMeasurable
      have hm2 := MeasureTheory.integral_map (μ := ν) hW2m.aemeasurable hc.aestronglyMeasurable
      have hR : (∫ w, Audit.A10234s32.empZeta n Xs' Ys' z.1 z.2 w * star (Audit.A10234s32.empZeta n Xs' Ys' u.1 u.2 w) ∂P') =
          ∫ w, F z (fun k => (Xs' k w, Ys' k w)) * star (F u (fun k => (Xs' k w, Ys' k w))) ∂P' :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w =>
          congrArg₂ (fun a b => a * star b)
            (empZeta_eq_obs (fun k => (Xs' k w, Ys' k w)) z)
            (empZeta_eq_obs (fun k => (Xs' k w, Ys' k w)) u))
      rw [hR, ← hm1, hlaw, hm2]; rfl
    have he3 : (∫ f, ‖Audit.A10234.obsProcess Z n z f‖ ^ 2 ∂ν) =
        ∫ w, Complex.normSq (Audit.A10234s32.empZeta n Xs' Ys' z.1 z.2 w) ∂P' := by
      have hc : Continuous (fun arr => ‖F z arr‖ ^ 2) := ((cont_empZeta z).norm).pow 2
      have hm1 := MeasureTheory.integral_map (μ := P') hW1m.aemeasurable hc.aestronglyMeasurable
      have hm2 := MeasureTheory.integral_map (μ := ν) hW2m.aemeasurable hc.aestronglyMeasurable
      have hR : (∫ w, Complex.normSq (Audit.A10234s32.empZeta n Xs' Ys' z.1 z.2 w) ∂P') =
          ∫ w, ‖F z (fun k => (Xs' k w, Ys' k w))‖ ^ 2 ∂P' :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => by
          dsimp only
          rw [Complex.normSq_eq_norm_sq]
          exact congrArg (fun a : ℂ => ‖a‖ ^ 2) (empZeta_eq_obs (fun k => (Xs' k w, Ys' k w)) z))
      rw [hR, ← hm1, hlaw, hm2]; rfl
    have hfcX : ∀ r, Audit.A10234s32.charFun P' X' r = Audit.A10234.fc μ X r := fun r => by
      unfold Audit.A10234s32.charFun Audit.A10234.fc
      have h1 := MeasureTheory.integral_map (μ := P') hX'm.aemeasurable (cont_ph r).aestronglyMeasurable
      have h2 := MeasureTheory.integral_map (μ := μ) hX.aemeasurable (cont_ph r).aestronglyMeasurable
      rw [hmap_X', h2] at h1
      calc (∫ ω, Complex.exp (Complex.I * ((inner ℝ r (X' ω) : ℝ) : ℂ)) ∂P')
          = ∫ ω, Audit.A10234.ph (X' ω) r ∂P' :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => by
              dsimp only [Audit.A10234.ph]
              exact congrArg (fun a : ℝ => Complex.exp (Complex.I * (a : ℂ))) (real_inner_comm (X' w) r))
        _ = ∫ w, Audit.A10234.ph (X w) r ∂μ := h1.symm
    have hfcY : ∀ r, Audit.A10234s32.charFun P' Y' r = Audit.A10234.fc μ Y r := fun r => by
      unfold Audit.A10234s32.charFun Audit.A10234.fc
      have h1 := MeasureTheory.integral_map (μ := P') hY'm.aemeasurable (cont_ph r).aestronglyMeasurable
      have h2 := MeasureTheory.integral_map (μ := μ) hY.aemeasurable (cont_ph r).aestronglyMeasurable
      rw [hmap_Y', h2] at h1
      calc (∫ ω, Complex.exp (Complex.I * ((inner ℝ r (Y' ω) : ℝ) : ℂ)) ∂P')
          = ∫ ω, Audit.A10234.ph (Y' ω) r ∂P' :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => by
              dsimp only [Audit.A10234.ph]
              exact congrArg (fun a : ℝ => Complex.exp (Complex.I * (a : ℂ))) (real_inner_comm (Y' w) r))
        _ = ∫ w, Audit.A10234.ph (Y w) r ∂μ := h1.symm
    dsimp only
    rw [he1, he2, he3]
    refine ⟨hres.1, ?_, ?_, ?_⟩
    · rw [hres.2.1]; unfold Audit.A10234s32.charCovR Audit.A10234.procCov
      simp only [hfcX, hfcY]; rfl
    · rw [hres.2.2.1]; simp only [hfcX, hfcY, Complex.normSq_eq_norm_sq]
      ring
    · have heq_d : (((n : ℝ) - 1) / (n : ℝ)) * (1 - ‖Audit.A10234.fc μ X z.1‖ ^ 2) *
          (1 - ‖Audit.A10234.fc μ Y z.2‖ ^ 2) =
          ∫ w, Complex.normSq (Audit.A10234s32.empZeta n Xs' Ys' z.1 z.2 w) ∂P' := by
        rw [hres.2.2.1]; simp only [hfcX, hfcY, Complex.normSq_eq_norm_sq]; ring
      rw [heq_d]; exact hres.2.2.2

end Sub.S10234s32
