import Mathlib
import Audit.A2945
import Audit.A2945s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2945s5

open MeasureTheory Filter Set Audit.A2945 Audit.A2945s5

private noncomputable def clip5 (t : ℝ) : UnitI :=
  ⟨min (max t 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem clip5_val (x : UnitI) : clip5 x.val = x := by
  apply Subtype.ext
  exact (min_eq_left (show max (x : ℝ) 0 ≤ 1 from max_le x.2.2 zero_le_one)).trans
    (max_eq_left x.2.1)

private theorem meas_clip5 : Measurable clip5 := by
  exact ((measurable_id.max measurable_const).min measurable_const).subtype_mk

private def restrict5 (f : ℝ → ℝ → ℝ) (hf : graphon f) : Graphon where
  toFun := fun z => f z.1 z.2
  measurable := hf.1.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd))
  symm := fun x y => (hf.2 _ x.2 _ y.2).2
  nonneg := fun z => (hf.2 _ z.1.2 _ z.2.2).1.1
  le_one := fun z => (hf.2 _ z.1.2 _ z.2.2).1.2

private noncomputable def extend5 (g : Graphon) (x y : ℝ) : ℝ :=
  g.toFun (clip5 x, clip5 y)

private theorem admissible5 (g : Graphon) : graphon (extend5 g) :=
  ⟨g.measurable.comp ((meas_clip5.comp measurable_fst).prodMk (meas_clip5.comp measurable_snd)),
    fun _ _ _ _ => ⟨⟨g.nonneg _, g.le_one _⟩, g.symm _ _⟩⟩

private def agrees5 (g : Graphon) (f : ℝ → ℝ → ℝ) :=
  ∀ x y : UnitI, g.toFun (x,y) = f x y

private theorem same5 (g : Graphon) : agrees5 g (extend5 g) := by
  intro x y
  simp only [extend5, clip5_val]

private theorem unit_integral5 (h : ℝ → ℝ) :
    (∫ x in Icc (0 : ℝ) 1, h x) = ∫ x : UnitI, h x ∂μ01 := by
  rw [← map_val_μ01]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).integral_map h

private theorem entropy5 {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {g : Graphon} {f : ℝ → ℝ → ℝ} (e : agrees5 g f) :
    IpGraphon p g = I p f := by
  have h : Integrable (fun z => ipScalar p (g.toFun z)) (μ01.prod μ01) :=
    IpGraphon_integrable hp hp' g
  unfold IpGraphon μ01sq I
  rw [integral_prod _ h, unit_integral5]
  apply integral_congr_ae
  filter_upwards with x
  rw [unit_integral5]
  apply integral_congr_ae
  filter_upwards with y
  rw [e, ipScalar_eq_raw, Ip]
  ring

private theorem triangles5 {g : Graphon} {f : ℝ → ℝ → ℝ} (e : agrees5 g f) :
    triangleDensity g = T f := by
  let h := fun z : UnitI × UnitI × UnitI =>
    g.toFun (z.1,z.2.1) * g.toFun (z.2.1,z.2.2) * g.toFun (z.2.2,z.1)
  have hi : Integrable h (μ01.prod (μ01.prod μ01)) := triangleDensity_integrable g
  unfold triangleDensity μ01cube T
  congr 1
  rw [integral_prod h hi, unit_integral5]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_prod _ hx, unit_integral5]
  apply integral_congr_ae
  filter_upwards with y
  rw [unit_integral5]
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (e x y) (e y z)) (e z x)

private theorem inf5 {p : ℝ} (hp : 0 < p) (hp' : p < 1) (t : ℝ) :
    Audit.A2945.phi p t = Audit.A2945s5.phi p t := by
  unfold Audit.A2945.phi Audit.A2945s5.phi
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨g, ht, rfl⟩
    exact ⟨extend5 g, admissible5 g, (triangles5 (same5 g)) ▸ ht, (entropy5 hp hp' (same5 g)).symm⟩
  · rintro ⟨f,hf,ht,rfl⟩
    have e : agrees5 (restrict5 f hf) f := fun _ _ => rfl
    exact ⟨restrict5 f hf, (triangles5 e).symm ▸ ht, (entropy5 hp hp' e).symm⟩

private theorem optimum5 {p : ℝ} (hp : 0 < p) (hp' : p < 1) (t : ℝ)
    {g : Graphon} {f : ℝ → ℝ → ℝ} (hf : graphon f) (e : agrees5 g f) :
    g ∈ Fstar p t ↔ optimized p t f := by
  change (t ≤ triangleDensity g ∧ IpGraphon p g = Audit.A2945.phi p t) ↔ _
  rw [triangles5 e, entropy5 hp hp' e, inf5 hp hp' t, optimized, and_iff_right hf]

private theorem constant5 (g : Graphon) (c : ℝ) (h : ∀ᵐ z ∂μ01sq, g.toFun z = c)
    {p t : ℝ} (hg : g ∈ Fstar p t) :
    ∃ (hc : 0 ≤ c) (hc' : c ≤ 1), constGraphon c hc hc' ∈ Fstar p t := by
  obtain ⟨a, ha⟩ := h.exists
  have hc : 0 ≤ c := ha ▸ g.nonneg a
  have hc' : c ≤ 1 := ha ▸ g.le_one a
  let k := constGraphon c hc hc'
  have m12 : MeasurePreserving (fun z : UnitI × UnitI × UnitI => (z.1,z.2.1)) μ01cube μ01sq :=
    (MeasurePreserving.id μ01).prod measurePreserving_fst
  have m13 : MeasurePreserving (fun z : UnitI × UnitI × UnitI => (z.1,z.2.2)) μ01cube μ01sq :=
    (MeasurePreserving.id μ01).prod measurePreserving_snd
  have m23 : MeasurePreserving (fun z : UnitI × UnitI × UnitI => (z.2.1,z.2.2)) μ01cube μ01sq :=
    measurePreserving_snd
  have ht : triangleDensity g = triangleDensity k := by
    unfold triangleDensity
    congr 1
    apply integral_congr_ae
    filter_upwards [m12.quasiMeasurePreserving.ae h, m13.quasiMeasurePreserving.ae h,
      m23.quasiMeasurePreserving.ae h] with z hxy hxz hyz
    rw [g.symm z.2.2 z.1, hxy, hxz, hyz]
    rfl
  have hi : IpGraphon p g = IpGraphon p k := by
    apply integral_congr_ae
    filter_upwards [h] with z hz
    exact congrArg (ipScalar p) hz
  exact ⟨hc,hc',ht ▸ hg.1, hi.symm.trans hg.2⟩

theorem solution : Audit.A2945.claim_5 ↔ Audit.A2945s5.claim_1 := by
  constructor
  · rintro ⟨p₀,h₀,H⟩
    refine ⟨min p₀ (1/2), lt_min h₀ (by norm_num), ?_⟩
    intro p hp hle
    have hp' : p < 1 := (le_min_iff.mp hle).2.trans_lt (by norm_num)
    obtain ⟨a,b,h₁,h₂,h₃,C,S,hs,hsub,hn⟩ := H p hp hp' (le_min_iff.mp hle).1
    refine ⟨a,b,h₁,h₂,h₃,?_,S,hs,hsub,?_⟩
    · intro t ht
      obtain ⟨hl,hu,hm⟩ := C t ht
      have hg : graphon (cfun t) :=
        ⟨measurable_const, fun _ _ _ _ => ⟨⟨hl, hu⟩,rfl⟩⟩
      exact (optimum5 hp hp' t hg (g := constGraphon _ hl hu) (fun _ _ => rfl)).mp hm
    · intro t ht f hf
      have hm := (optimum5 hp hp' t hf.1 (g := restrict5 f hf.1) (fun _ _ => rfl)).mpr hf
      rintro ⟨d, hd⟩
      exact hn t ht _ hm ⟨d, Eventually.of_forall (fun z => hd _ z.1.2 _ z.2.2)⟩
  · rintro ⟨p₀,h₀,H⟩
    refine ⟨p₀,h₀,?_⟩
    intro p hp hp' hle
    obtain ⟨a,b,h₁,h₂,h₃,C,S,hs,hsub,hn⟩ := H p hp hle
    refine ⟨a,b,h₁,h₂,h₃,?_,S,hs,hsub,?_⟩
    · intro t ht
      have hg := C t ht
      have hb := (hg.1.2 0 (by simp) 0 (by simp)).1
      exact ⟨hb.1,hb.2,(optimum5 hp hp' t hg.1 (g := constGraphon _ hb.1 hb.2)
        (fun _ _ => rfl)).mpr hg⟩
    · intro t ht g hg
      rintro ⟨c, hc⟩
      obtain ⟨hl,hu,hm⟩ := constant5 g c hc hg
      let v := constGraphon _ hl hu
      have hv := (optimum5 hp hp' t (admissible5 v) (same5 v)).mp hm
      exact hn t ht _ hv ⟨c, fun _ _ _ _ => rfl⟩

end Sub.S2945s5
