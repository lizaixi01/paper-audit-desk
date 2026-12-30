import Mathlib
import Audit.A2945
import Audit.A2945s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2945s1

open MeasureTheory Filter Topology Set Audit.A2945 Audit.A2945s1

abbrev I := Set.Icc (0 : ℝ) 1
abbrev Raw := ℝ × ℝ → ℝ

def unitGraph {a : Raw} (ha : a ∈ graphonSpace) : Graphon where
  toFun z := a (z.1.val,z.2.val)
  measurable := ha.1.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  symm x y := (ha.2 _ x.property _ y.property).1
  nonneg z := (ha.2 _ z.1.property _ z.2.property).2.1
  le_one z := (ha.2 _ z.1.property _ z.2.property).2.2

def coord : UnitI × UnitI → ℝ × ℝ := Prod.map Subtype.val Subtype.val

lemma valMP : MeasurePreserving (Subtype.val : UnitI → ℝ) μ01 (volume.restrict I) :=
  ⟨measurable_subtype_coe, map_val_μ01⟩

lemma valEmb : MeasurableEmbedding (Subtype.val : UnitI → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

lemma coordMP : MeasurePreserving coord μ01sq (volume.restrict (I ×ˢ I)) := by
  have h := valMP.prod valMP
  rw [Measure.prod_restrict] at h
  exact h

lemma coordEmb : MeasurableEmbedding coord := valEmb.prodMap valEmb

noncomputable def realGraph (f : Graphon) : Raw :=
  Function.extend coord f.toFun (fun _ => 0)

lemma realGraph_apply (f : Graphon) (z : UnitI × UnitI) :
    realGraph f (coord z) = f.toFun z :=
  coordEmb.injective.extend_apply _ _ _

lemma realGraph_mem (f : Graphon) : realGraph f ∈ graphonSpace := by
  refine ⟨coordEmb.measurable_extend f.measurable measurable_const, ?_⟩
  intro x hx y hy
  let u : UnitI := ⟨x,hx⟩
  let v : UnitI := ⟨y,hy⟩
  change realGraph f (coord (u,v)) = realGraph f (coord (v,u)) ∧
    0 ≤ realGraph f (coord (u,v)) ∧ realGraph f (coord (u,v)) ≤ 1
  rw [realGraph_apply, realGraph_apply]
  exact ⟨f.symm u v, f.nonneg _, f.le_one _⟩

lemma unit_real (f : Graphon) : unitGraph (realGraph_mem f) = f := by
  have extG : ∀ a b : Graphon, a.toFun = b.toFun → a = b := by
    rintro ⟨a,_,_,_,_⟩ ⟨b,_,_,_,_⟩ h
    change a = b at h
    subst b
    rfl
  exact extG _ _ (funext (realGraph_apply f))

lemma image_sub (S : Set UnitI) : Subtype.val '' S ⊆ I := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

lemma rect_eq (a b : Raw) {S T : Set ℝ} (hs : S ⊆ I) (ht : T ⊆ I)
    (ms : MeasurableSet S) (mt : MeasurableSet T) :
    (∫ z in S ×ˢ T, a z - b z) =
    ∫ z in ((Subtype.val ⁻¹' S : Set UnitI) ×ˢ (Subtype.val ⁻¹' T : Set UnitI)),
      (a (coord z) - b (coord z)) ∂μ01sq := by
  have hh := coordMP.setIntegral_preimage_emb coordEmb (fun z => a z - b z) (S ×ˢ T)
  rw [Measure.restrict_restrict (ms.prod mt),
    inter_eq_self_of_subset_left (Set.prod_mono hs ht)] at hh
  exact hh.symm

set_option maxHeartbeats 1200000 in
lemma cut_eq (a b : Raw) (f g : Graphon)
    (hf : ∀ z, a (coord z) = f.toFun z) (hg : ∀ z, b (coord z) = g.toFun z) :
    Audit.A2945s1.cutDist a b = Audit.A2945.cutDist f g := by
  unfold Audit.A2945s1.cutDist Audit.A2945.cutDist
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨S,T,ms,mt,hs,ht,rfl⟩
    refine ⟨_,_,measurable_subtype_coe ms,measurable_subtype_coe mt,?_⟩
    rw [rect_eq a b hs ht ms mt]
    simp only [hf,hg]
  · rintro ⟨S,T,ms,mt,rfl⟩
    have m := valEmb.measurableSet_image.mpr ms
    have n := valEmb.measurableSet_image.mpr mt
    refine ⟨_,_,m,n,image_sub S,image_sub T,?_⟩
    rw [rect_eq a b (image_sub S) (image_sub T) m n,
      Set.preimage_image_eq _ Subtype.val_injective, Set.preimage_image_eq _ Subtype.val_injective]
    simp only [hf,hg]

lemma unit_mass {S : Set ℝ} (h : MeasurableSet S) (hs : S ⊆ I) :
    μ01 (Subtype.val ⁻¹' S) = volume S := by
  rw [μ01_apply_preimage S h, inter_eq_self_of_subset_left hs]

set_option maxHeartbeats 1400000 in
lemma restrict_bij (s : ℝ → ℝ) (hs : s ∈ mpBijections) :
    ∃ σ : MPBij, ∀ x : UnitI, s x.val = (σ.equiv x).val := by
  let e : UnitI ≃ UnitI := hs.2.1.equiv s
  have he (x : UnitI) : (e x).val = s x.val := rfl
  have me : Measurable e := (hs.1.comp measurable_subtype_coe).subtype_mk
  have emb := me.measurableEmbedding e.injective
  have mi : Measurable e.symm := by
    intro S hS
    have eq : e.symm ⁻¹' S = e '' S := by
      ext x
      constructor
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        simpa only [mem_preimage, Equiv.symm_apply_apply] using hy
    rw [eq]
    exact emb.measurableSet_image.mpr hS
  have upper (S : Set UnitI) (hS : MeasurableSet S) : μ01 (e ⁻¹' S) ≤ μ01 S := by
    have m := valEmb.measurableSet_image.mpr hS
    have sub : e ⁻¹' S ⊆ Subtype.val ⁻¹' (s ⁻¹' (Subtype.val '' S)) := by
      intro x hx
      exact ⟨e x,hx,he x⟩
    calc
      μ01 (e ⁻¹' S) ≤ μ01 (Subtype.val ⁻¹' (s ⁻¹' (Subtype.val '' S))) := measure_mono sub
      _ = volume ((s ⁻¹' (Subtype.val '' S)) ∩ I) := μ01_apply_preimage _ (hs.1 m)
      _ ≤ volume (s ⁻¹' (Subtype.val '' S)) := measure_mono inter_subset_left
      _ = volume (Subtype.val '' S) := hs.2.2 _ m (image_sub S)
      _ = μ01 S := by
        rw [← unit_mass m (image_sub S), preimage_image_eq _ Subtype.val_injective]
  have mp : MeasurePreserving e μ01 μ01 := by
    refine ⟨me,?_⟩
    ext S hS
    rw [Measure.map_apply me hS]
    refine le_antisymm (upper S hS) ?_
    have hc := upper Sᶜ hS.compl
    rw [preimage_compl] at hc
    have h := tsub_le_tsub_left hc (μ01 univ)
    rw [← measure_compl hS.compl (measure_ne_top _ _),
      ← measure_compl (me hS).compl (measure_ne_top _ _), compl_compl, compl_compl] at h
    exact h
  exact ⟨⟨⟨e,me,mi⟩,mp⟩,fun x => (he x).symm⟩

set_option maxHeartbeats 1200000 in
lemma extend_bij (σ : MPBij) :
    ∃ s ∈ mpBijections, ∀ x : UnitI, s x.val = (σ.equiv x).val := by
  let s : ℝ → ℝ := Function.extend Subtype.val (fun x : UnitI => (σ.equiv x).val) id
  have h (x : UnitI) : s x.val = (σ.equiv x).val :=
    Subtype.val_injective.extend_apply _ _ _
  have m : Measurable s := valEmb.measurable_extend
    (measurable_subtype_coe.comp σ.equiv.measurable) measurable_id
  refine ⟨s,⟨m,?_,?_⟩,h⟩
  · constructor
    · intro x hx
      rw [h ⟨x,hx⟩]
      exact (σ.equiv ⟨x,hx⟩).property
    · constructor
      · intro x hx y hy he
        rw [h ⟨x,hx⟩, h ⟨y,hy⟩] at he
        exact congrArg Subtype.val (σ.equiv.injective (Subtype.ext he))
      · intro y hy
        let z : UnitI := ⟨y,hy⟩
        refine ⟨(σ.equiv.symm z).val,(σ.equiv.symm z).property,?_⟩
        rw [h, σ.equiv.apply_symm_apply]
  · intro S hS hsub
    have sub : s ⁻¹' S ⊆ I := by
      intro x hx
      by_cases hx' : x ∈ I
      · exact hx'
      · have hnot : ¬∃ y : UnitI, y.val = x := by
          rintro ⟨y,rfl⟩
          exact hx' y.property
        change s x ∈ S at hx
        unfold s at hx
        rw [Function.extend_apply' _ _ _ hnot] at hx
        exact hsub hx
    have e : (Subtype.val ⁻¹' (s ⁻¹' S) : Set UnitI) =
        σ.equiv ⁻¹' (Subtype.val ⁻¹' S) := by
      ext x
      change s x.val ∈ S ↔ (σ.equiv x).val ∈ S
      rw [h]
    rw [← unit_mass (m hS) sub, ← unit_mass hS hsub, e,
      ← Measure.map_apply σ.equiv.measurable (measurable_subtype_coe hS), σ.mp.map_eq]

lemma qdist (f g : Graphon) : dist (toQuot f) (toQuot g) = cutMetric f g := rfl

lemma qout (x : GraphonQuot) : toQuot x.out = x := Quotient.out_eq x

def pack (x : GraphonQuot) : Set Raw :=
  {a | ∃ ha : a ∈ graphonSpace, toQuot (unitGraph ha) = x}

lemma real_mem (f : Graphon) : realGraph f ∈ pack (toQuot f) :=
  ⟨realGraph_mem f, congrArg toQuot (unit_real f)⟩

lemma out_mem (x : GraphonQuot) : realGraph x.out ∈ pack x := by
  exact ⟨realGraph_mem _, (congrArg toQuot (unit_real _)).trans (qout x)⟩

set_option maxHeartbeats 1500000 in
lemma orbit_eq {b : Raw} (hb : b ∈ graphonSpace) :
    orbitClosure b = pack (toQuot (unitGraph hb)) := by
  ext a
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    rw [← dist_eq_zero, qdist]
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (cutMetric_nonneg _ _)
    obtain ⟨_,⟨s,hs,rfl⟩,hcut⟩ := h ε hε
    obtain ⟨σ,hσ⟩ := restrict_bij s hs
    have e (z : UnitI × UnitI) : orbitAct s b (coord z) =
        ((unitGraph hb).pullback σ).toFun z := by
      change b (s z.1.val,s z.2.val) = b ((σ.equiv z.1).val,(σ.equiv z.2).val)
      rw [hσ,hσ]
    rw [cut_eq _ _ (unitGraph ha) _ (fun _ => rfl) e] at hcut
    rw [zero_add]
    exact lt_of_le_of_lt (cutMetric_le_cutDist_pullback _ _ _) hcut
  · rintro ⟨ha,h⟩
    rw [← dist_eq_zero, qdist] at h
    refine ⟨ha, fun ε hε => ?_⟩
    obtain ⟨_,⟨σ,rfl⟩,hr⟩ := exists_lt_of_csInf_lt
      (cutMetric_set_nonempty (unitGraph ha) (unitGraph hb))
      (show cutMetric (unitGraph ha) (unitGraph hb) < ε by rw [h]; exact hε)
    obtain ⟨s,hs,hσ⟩ := extend_bij σ
    refine ⟨orbitAct s b,⟨s,hs,rfl⟩,?_⟩
    have e (z : UnitI × UnitI) : orbitAct s b (coord z) =
        ((unitGraph hb).pullback σ).toFun z := by
      change b (s z.1.val,s z.2.val) = b ((σ.equiv z.1).val,(σ.equiv z.2).val)
      rw [hσ,hσ]
    rwa [cut_eq _ _ (unitGraph ha) _ (fun _ => rfl) e]

lemma pack_mem (x : GraphonQuot) : pack x ∈ graphonQuotient := by
  refine ⟨realGraph x.out,realGraph_mem _,?_⟩
  rw [orbit_eq (realGraph_mem _), unit_real, qout]

lemma pack_all {A : Set Raw} (h : A ∈ graphonQuotient) :
    ∃ x : GraphonQuot, A = pack x := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨_,orbit_eq hb⟩

set_option maxHeartbeats 1500000 in
lemma delta_eq (x y : GraphonQuot) : deltaBox (pack x) (pack y) = dist x y := by
  let s := {v : ℝ | ∃ a ∈ pack x, ∃ b ∈ pack y, v = Audit.A2945s1.cutDist a b}
  have lower : dist x y ∈ lowerBounds s := by
    rintro _ ⟨a,⟨ha,hx⟩,b,⟨hb,hy⟩,rfl⟩
    rw [← hx, ← hy, qdist, cut_eq a b (unitGraph ha) (unitGraph hb)
      (fun _ => rfl) (fun _ => rfl)]
    exact cutMetric_le_cutDist _ _
  change sInf s = _
  refine le_antisymm ?_ (le_csInf ⟨_,_,out_mem x,_,out_mem y,rfl⟩ lower)
  have d : dist x y = cutMetric x.out y.out := by rw [← qdist, qout, qout]
  rw [d]
  apply le_csInf (cutMetric_set_nonempty _ _)
  rintro _ ⟨σ,rfl⟩
  have hz : toQuot (y.out.pullback σ) = y := by
    refine Eq.trans ?_ (qout y)
    symm
    rw [← dist_eq_zero, qdist]
    refine le_antisymm ?_ (cutMetric_nonneg _ _)
    exact (cutMetric_le_cutDist_pullback _ _ σ.symm).trans (by
      have e : (y.out.pullback σ).pullback σ.symm = y.out := by
        simp [Graphon.pullback, MPBij.symm]
      rw [e, cutDist_self])
  have hy := real_mem (y.out.pullback σ)
  rw [hz] at hy
  exact csInf_le (show BddBelow s from ⟨_,lower⟩)
    ⟨_,out_mem x,_,hy,(cut_eq _ _ _ _ (realGraph_apply _) (realGraph_apply _)).symm⟩

lemma scalar_eq (p u : ℝ) : ipScalar p u = entropyFun p u := by
  unfold ipScalar entropyFun
  split_ifs <;> simp_all [mul_assoc]

lemma cont_entropy (p : ℝ) (hp : 0 < p) (hq : p < 1) : Continuous (entropyFun p) := by
  have h (b : ℝ) (hb : 0 < b) : Continuous (fun u : ℝ => u * Real.log (u / b)) := by
    have e : (fun u : ℝ => u * Real.log (u / b)) =
        fun u => u * Real.log u - u * Real.log b := by
      funext u
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.log_div hu hb.ne', mul_sub]
    rw [e]
    exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
  unfold entropyFun
  simp only [mul_assoc]
  exact (continuous_const.mul (h p hp)).add (continuous_const.mul
    ((h (1-p) (sub_pos.mpr hq)).comp (continuous_const.sub continuous_id)))

set_option maxHeartbeats 1500000 in
lemma entropy_eq (p : ℝ) (hp : 0 < p) (hq : p < 1) {a : Raw} (ha : a ∈ graphonSpace) :
    entropyGraphon p a = IpGraphon p (unitGraph ha) := by
  let f := unitGraph ha
  have hc := cont_entropy p hp hq
  obtain ⟨B,hB⟩ := (show IsCompact I from isCompact_Icc).exists_bound_of_continuousOn
    hc.continuousOn
  have hi : Integrable (fun z => entropyFun p (f.toFun z)) (μ01.prod μ01) :=
    Integrable.of_bound (hc.measurable.comp f.measurable).aestronglyMeasurable B
      (Eventually.of_forall fun z => hB _ ⟨f.nonneg z,f.le_one z⟩)
  unfold entropyGraphon IpGraphon
  simp only [scalar_eq]
  change (∫ x in I, ∫ y in I, entropyFun p (a (x,y))) =
    ∫ z, entropyFun p (f.toFun z) ∂(μ01.prod μ01)
  rw [integral_prod _ hi]
  have outer := valMP.integral_comp valEmb
    (fun x => ∫ y in I, entropyFun p (a (x,y)))
  refine outer.symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (valMP.integral_comp valEmb
    (fun y => entropyFun p (a (x.val,y)))).symm

lemma entropy_real (p : ℝ) (hp : 0 < p) (hq : p < 1) (f : Graphon) :
    entropyGraphon p (realGraph f) = IpGraphon p f := by
  rw [entropy_eq p hp hq (realGraph_mem f), unit_real]

def invQ (p : ℝ) := ∀ f g : Graphon, toQuot f = toQuot g → IpGraphon p f = IpGraphon p g

def invC (p : ℝ) := ∀ A ∈ graphonQuotient, ∀ f ∈ A, ∀ g ∈ A,
    entropyGraphon p f = entropyGraphon p g

lemma inv_eq (p : ℝ) (hp : 0 < p) (hq : p < 1) : invQ p ↔ invC p := by
  constructor
  · intro h A hA
    obtain ⟨x,rfl⟩ := pack_all hA
    rintro a ⟨ha,hx⟩ b ⟨hb,hy⟩
    rw [entropy_eq p hp hq ha, entropy_eq p hp hq hb]
    exact h _ _ (hx.trans hy.symm)
  · intro h f g he
    have hg := real_mem g
    rw [← he] at hg
    rw [← entropy_real p hp hq f, ← entropy_real p hp hq g]
    exact h _ (pack_mem _) _ (real_mem f) _ hg

lemma class_eq (p : ℝ) (hp : 0 < p) (hq : p < 1) (h : invC p) (x : GraphonQuot) :
    entropyClass p (pack x) = IpQuot p x := by
  have e : entropyGraphon p '' pack x = {IpQuot p x} := by
    ext r
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (h _ (pack_mem x) _ ha _ (out_mem x)).trans (entropy_real p hp hq x.out)
    · rintro (rfl : r = IpQuot p x)
      exact ⟨_,out_mem x,entropy_real p hp hq x.out⟩
  rw [entropyClass,e,csInf_singleton]

def semiC (p : ℝ) := ∀ A ∈ graphonQuotient, ∀ e > 0, ∃ d > 0,
    ∀ B ∈ graphonQuotient, deltaBox B A < d → entropyClass p A - e < entropyClass p B

lemma semi_eq (p : ℝ) (hp : 0 < p) (hq : p < 1) (h : invC p) :
    LowerSemicontinuous (IpQuot p) ↔ semiC p := by
  constructor
  · intro l A hA ε hε
    obtain ⟨x,rfl⟩ := pack_all hA
    obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
      (l x (IpQuot p x - ε) (sub_lt_self _ hε))
    refine ⟨d,hd,?_⟩
    intro B hB hdist
    obtain ⟨y,rfl⟩ := pack_all hB
    rw [delta_eq] at hdist
    rw [class_eq p hp hq h, class_eq p hp hq h]
    exact hd' hdist
  · intro l x r hr
    obtain ⟨d,hd,hd'⟩ := l _ (pack_mem x) (IpQuot p x - r) (sub_pos.mpr hr)
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨d,hd,?_⟩
    intro y hdist
    have hy := hd' _ (pack_mem y) (by rw [delta_eq]; exact hdist)
    rw [class_eq p hp hq h, class_eq p hp hq h, sub_sub_cancel] at hy
    exact hy

theorem solution : Audit.A2945.claim_1 ↔ Audit.A2945s1.claim_1 := by
  unfold Audit.A2945.claim_1 Audit.A2945s1.claim_1
  refine forall_congr' fun p => ?_
  constructor
  · intro h hpq
    obtain ⟨i,l⟩ := h hpq.1 hpq.2
    have j := (inv_eq p hpq.1 hpq.2).mp i
    exact ⟨j,(semi_eq p hpq.1 hpq.2 j).mp l⟩
  · intro h hp hq
    obtain ⟨j,l⟩ := h ⟨hp,hq⟩
    exact ⟨(inv_eq p hp hq).mpr j,(semi_eq p hp hq j).mpr l⟩

end Sub.S2945s1
