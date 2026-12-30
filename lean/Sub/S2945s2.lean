import Mathlib
import Audit.A2945
import Audit.A2945s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2945s2

open MeasureTheory Filter Topology Set Audit.A2945 Audit.A2945s2

abbrev RawZ := ↥I01 → ↥I01 → ℝ

def rawZ (f : Graphon) : RawZ := fun x y => f.toFun (x,y)

lemma rawW (f : Graphon) : rawZ f ∈ W :=
  ⟨f.measurable, fun x y => ⟨f.nonneg (x,y), f.le_one (x,y)⟩, f.symm⟩

lemma liftW {a : RawZ} (h : a ∈ W) : ∃ f : Graphon, rawZ f = a :=
  ⟨⟨Function.uncurry a, h.1, h.2.2, fun z => (h.2.1 z.1 z.2).1,
    fun z => (h.2.1 z.1 z.2).2⟩, rfl⟩

def coordZ : UnitI × UnitI → ℝ × ℝ :=
  Prod.map Subtype.val Subtype.val

lemma coordMP : MeasurePreserving coordZ μ01sq
    (volume.restrict (I01 ×ˢ I01)) := by
  have h : MeasurePreserving (Subtype.val : UnitI → ℝ) μ01 (volume.restrict I01) :=
    ⟨measurable_subtype_coe, map_val_μ01⟩
  have hh := h.prod h
  rw [Measure.prod_restrict] at hh
  exact hh

lemma coordEmb : MeasurableEmbedding coordZ :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)

lemma extRaw (f : Graphon) (z : UnitI × UnitI) :
    extendToReal (rawZ f) (coordZ z).1 (coordZ z).2 = f.toFun z := by
  unfold extendToReal
  rw [dif_pos (show (coordZ z).1 ∈ I01 ∧ (coordZ z).2 ∈ I01 from
    ⟨z.1.property, z.2.property⟩)]
  rfl

lemma rectZ (f g : Graphon) {S T : Set ℝ} (hs : S ⊆ I01) (ht : T ⊆ I01)
    (ms : MeasurableSet S) (mt : MeasurableSet T) :
    (∫ z in S ×ˢ T, extendToReal (rawZ f) z.1 z.2 -
      extendToReal (rawZ g) z.1 z.2) =
    ∫ z in ((Subtype.val ⁻¹' S : Set UnitI) ×ˢ (Subtype.val ⁻¹' T : Set UnitI)),
      (f.toFun z - g.toFun z) ∂μ01sq := by
  have hh := coordMP.setIntegral_preimage_emb coordEmb
    (fun z => extendToReal (rawZ f) z.1 z.2 - extendToReal (rawZ g) z.1 z.2)
    (S ×ˢ T)
  rw [Measure.restrict_restrict (ms.prod mt),
    inter_eq_self_of_subset_left (Set.prod_mono hs ht)] at hh
  simp only [Function.comp_apply, extRaw] at hh
  exact hh.symm

set_option maxHeartbeats 1700000 in
lemma boxZ (f g : Graphon) :
    dBox (rawZ f) (rawZ g) = cutDist f g := by
  unfold dBox cutDist
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨S,T,hs,ht,ms,mt,rfl⟩
    exact ⟨_,_,measurable_subtype_coe ms,measurable_subtype_coe mt,
      congrArg abs (rectZ f g hs ht ms mt)⟩
  · rintro ⟨S,T,ms,mt,rfl⟩
    have sub : ∀ A : Set UnitI, Subtype.val '' A ⊆ I01 := by
      rintro A _ ⟨x,_,rfl⟩
      exact x.property
    have m := (MeasurableEmbedding.subtype_coe
      (show MeasurableSet I01 from measurableSet_Icc))
    refine ⟨_,_,sub S,sub T,m.measurableSet_image.mpr ms,m.measurableSet_image.mpr mt,?_⟩
    rw [rectZ f g (sub S) (sub T) (m.measurableSet_image.mpr ms)
      (m.measurableSet_image.mpr mt), Set.preimage_image_eq _ Subtype.val_injective,
      Set.preimage_image_eq _ Subtype.val_injective]

def mpLeft (σ : MeasPresBij) : MPBij :=
  ⟨⟨σ.toEquiv, σ.measurable_toFun, σ.measurable_invFun⟩, σ.measurePreserving'⟩

def mpRight (σ : MPBij) : MeasPresBij :=
  ⟨σ.equiv.toEquiv, σ.equiv.measurable, σ.equiv.symm.measurable, σ.mp⟩

noncomputable def packZ (f : Graphon) : ↥Wtilde :=
  ⟨tau (rawZ f), rawZ f, rawW f, rfl⟩

lemma qdist (f g : Graphon) : dist (toQuot f) (toQuot g) = cutMetric f g := rfl

lemma qout (x : GraphonQuot) : toQuot x.out = x := Quotient.out_eq x

set_option maxHeartbeats 1700000 in
lemma inPack (f g : Graphon) :
    rawZ f ∈ (packZ g).val ↔ toQuot f = toQuot g := by
  rw [← dist_eq_zero, qdist]
  constructor
  · intro h
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (cutMetric_nonneg _ _)
    obtain ⟨σ,hσ⟩ := h.2 ε hε
    change dBox (rawZ f) (rawZ (g.pullback (mpLeft σ))) < ε at hσ
    rw [boxZ] at hσ
    rw [zero_add]
    exact lt_of_le_of_lt (cutMetric_le_cutDist_pullback _ _ _) hσ
  · intro h
    refine ⟨rawW f, fun ε hε => ?_⟩
    obtain ⟨r,⟨σ,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (cutMetric_set_nonempty f g)
      (show cutMetric f g < ε by rw [h]; exact hε)
    refine ⟨mpRight σ, ?_⟩
    change dBox (rawZ f) (rawZ (g.pullback σ)) < ε
    rwa [boxZ]

lemma packEq (f g : Graphon) :
    packZ f = packZ g ↔ toQuot f = toQuot g := by
  constructor
  · intro h
    apply (inPack f g).mp
    rw [← h]
    exact (inPack f f).mpr rfl
  · intro h
    apply Subtype.ext
    ext a
    constructor
    · intro ha
      obtain ⟨b,rfl⟩ := liftW (a := a) ha.1
      exact (inPack b g).mpr (((inPack b f).mp ha).trans h)
    · intro ha
      obtain ⟨b,rfl⟩ := liftW (a := a) ha.1
      exact (inPack b f).mpr (((inPack b g).mp ha).trans h.symm)

lemma packOnto : Function.Surjective packZ := by
  rintro ⟨s,a,ha,rfl⟩
  obtain ⟨f,rfl⟩ := liftW ha
  exact ⟨f,rfl⟩

noncomputable def eqvZ : GraphonQuot ≃ ↥Wtilde :=
  Equiv.ofBijective (fun x => packZ x.out) (by
    constructor
    · intro x y h
      exact (qout x).symm.trans (((packEq _ _).mp h).trans (qout y))
    · intro y
      obtain ⟨f,rfl⟩ := packOnto y
      exact ⟨toQuot f, (packEq _ _).mpr (qout _)⟩)

lemma eqvQ (f : Graphon) : eqvZ (toQuot f) = packZ f :=
  (packEq _ _).mpr (qout _)

lemma inEqv (f : Graphon) (x : GraphonQuot) :
    rawZ f ∈ (eqvZ x).val ↔ toQuot f = x :=
  (inPack f x.out).trans (by rw [qout])

set_option maxHeartbeats 1700000 in
lemma deltaZ (x y : GraphonQuot) :
    deltaBox (eqvZ x) (eqvZ y) = dist x y := by
  let s := {r : ℝ | ∃ a ∈ (eqvZ x).val, ∃ b ∈ (eqvZ y).val, r = dBox a b}
  have lower : dist x y ∈ lowerBounds s := by
    rintro r ⟨a,ha,b,hb,rfl⟩
    obtain ⟨f,rfl⟩ := liftW (a := a) ha.1
    obtain ⟨g,rfl⟩ := liftW (a := b) hb.1
    rw [boxZ, ← (inEqv f x).mp ha, ← (inEqv g y).mp hb, qdist]
    exact cutMetric_le_cutDist f g
  have hx := (inEqv x.out x).mpr (qout x)
  have hy := (inEqv y.out y).mpr (qout y)
  change sInf s = _
  refine le_antisymm ?_ (le_csInf ⟨_,_,hx,_,hy,rfl⟩ lower)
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
  exact csInf_le (show BddBelow s from ⟨_,lower⟩)
    ⟨_,hx,_,(inEqv _ y).mpr hz,(boxZ _ _).symm⟩

set_option maxHeartbeats 1700000 in
noncomputable def homeZ : GraphonQuot ≃ₜ ↥Wtilde where
  toEquiv := eqvZ
  continuous_toFun := by
    rw [continuous_def]
    intro U hu
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,hr,h⟩ := hu (eqvZ x) hx
    refine ⟨r,hr,fun y hy => h (eqvZ y) ?_⟩
    rw [deltaZ, dist_comm]
    exact hy
  continuous_invFun := by
    rw [continuous_def]
    intro U hu x hx
    obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hu (eqvZ.symm x) hx
    refine ⟨r,hr,fun y hy => h ?_⟩
    change eqvZ.symm y ∈ Metric.ball (eqvZ.symm x) r
    rw [Metric.mem_ball, dist_comm, ← deltaZ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hy

abbrev SqZ := UnitI × UnitI

lemma unitBoundZ {d : SqZ → ℝ} (hd : Integrable d μ01sq)
    (bd : ∀ z, |d z| ≤ 1) (s : Set SqZ) :
    ‖∫ z in s, d z ∂μ01sq‖ ≤ ∫ _ in s, (1 : ℝ) ∂μ01sq :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono hd.norm.integrableOn (integrable_const _)
      (fun z => by simpa only [Real.norm_eq_abs] using bd z))

set_option maxHeartbeats 1700000 in
lemma weakSetsZ (d : ℕ → SqZ → ℝ) (hd : ∀ i, Integrable (d i) μ01sq)
    (bd : ∀ i z, |d i z| ≤ 1)
    (hr : ∀ S T : Set UnitI, MeasurableSet S → MeasurableSet T →
      Tendsto (fun i => ∫ z in S ×ˢ T, d i z ∂μ01sq) atTop (𝓝 0)) :
    ∀ s : Set SqZ, MeasurableSet s →
      Tendsto (fun i => ∫ z in s, d i z ∂μ01sq) atTop (𝓝 0) := by
  have hu : Tendsto (fun i => ∫ z, d i z ∂μ01sq) atTop (𝓝 0) := by
    simpa using hr _ _ MeasurableSet.univ MeasurableSet.univ
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Tendsto (fun i => ∫ z in s, d i z ∂μ01sq) atTop (𝓝 0))
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨s,hs,t,ht,rfl⟩
    exact hr s t hs ht
  · intro s hs ih
    have h := hu.sub ih
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    change (∫ z, d i z ∂μ01sq) - (∫ z in s, d i z ∂μ01sq) =
      ∫ z in sᶜ, d i z ∂μ01sq
    apply sub_eq_iff_eq_add.mpr
    rw [← integral_indicator hs.compl, ← integral_indicator hs,
      ← integral_add ((hd i).indicator hs.compl) ((hd i).indicator hs)]
    congr 1
    funext z
    by_cases hz : z ∈ s <;> simp [hz]
  · intro s hdis hm ih
    have hb : Summable (fun k => ∫ _ in s k, (1 : ℝ) ∂μ01sq) :=
      (hasSum_integral_iUnion hm hdis (integrable_const (1 : ℝ)).integrableOn).summable
    have h : Tendsto
        (fun i : ℕ => ∑' k, ∫ z in s k, d i z ∂μ01sq)
        atTop (𝓝 (∑' _k : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hb ?_ ?_
      all_goals
        first
        | exact ih
        | exact Eventually.of_forall
            (fun (i : ℕ) (k : ℕ) => unitBoundZ (hd i) (bd i) (s k))
        | exact fun (i : ℕ) (k : ℕ) => unitBoundZ (hd i) (bd i) (s k)
    rw [tsum_zero] at h
    exact h.congr' (Eventually.of_forall fun i =>
      (hasSum_integral_iUnion hm hdis (hd i).integrableOn).tsum_eq)

set_option maxHeartbeats 1700000 in
lemma approxZ (d : ℕ → SqZ → ℝ) (hd : ∀ i, Integrable (d i) μ01sq)
    (hw : ∀ s : Set SqZ, MeasurableSet s →
      Tendsto (fun i => ∫ z in s, d i z ∂μ01sq) atTop (𝓝 0))
    (δ : ℝ) (hp : 0 < δ) (n : ℕ) (a : SqZ → ℝ) (ma : Measurable a)
    (ba : ∀ z, 0 ≤ a z ∧ a z ≤ n * δ + δ) :
    ∃ b : SqZ → ℝ, (∀ z, |a z - b z| ≤ δ) ∧
      (∀ i, Integrable (fun z => b z * d i z) μ01sq) ∧
      Tendsto (fun i => ∫ z, b z * d i z ∂μ01sq) atTop (𝓝 0) := by
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ => 0, fun z => ?_, by simp, by simp⟩
    simpa [abs_of_nonneg (ba z).1] using (ba z).2
  | succ n ih =>
    let s := {z | δ ≤ a z}
    have ms : MeasurableSet s := measurableSet_le measurable_const ma
    let c := s.indicator (fun _ => δ)
    have mc : Measurable c := measurable_const.indicator ms
    have bc : ∀ z, 0 ≤ a z - c z ∧ a z - c z ≤ (n : ℝ) * δ + δ := by
      intro z
      have hz := ba z
      push_cast at hz
      by_cases hz' : z ∈ s
      · rw [show c z = δ from Set.indicator_of_mem hz' _]
        change δ ≤ a z at hz'
        constructor <;> nlinarith
      · rw [show c z = 0 from Set.indicator_of_notMem hz' _]
        change ¬δ ≤ a z at hz'
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨b,be,bi,bt⟩ := ih (fun z => a z - c z) (ma.sub mc) bc
    have ec (i : ℕ) : (fun z => c z * d i z) = s.indicator (fun z => δ * d i z) := by
      funext z
      by_cases hz : z ∈ s <;> simp [c, hz]
    have ci (i : ℕ) : Integrable (fun z => c z * d i z) μ01sq := by
      rw [ec]
      exact ((hd i).const_mul δ).indicator ms
    have e (i : ℕ) : (fun z => (b z + c z) * d i z) =
        fun z => b z * d i z + c z * d i z := by funext z; ring
    refine ⟨fun z => b z + c z, fun z => ?_, fun i => ?_, ?_⟩
    · change |a z - (b z + c z)| ≤ δ
      rw [add_comm, ← sub_sub]
      exact be z
    · change Integrable (fun z => (b z + c z) * d i z) μ01sq
      rw [e]
      exact (bi i).add (ci i)
    · have h := bt.add ((hw s ms).const_mul δ)
      rw [mul_zero, add_zero] at h
      refine h.congr' (Eventually.of_forall fun i => ?_)
      change (∫ z, b z * d i z ∂μ01sq) + δ * (∫ z in s, d i z ∂μ01sq) =
        ∫ z, (b z + c z) * d i z ∂μ01sq
      rw [e, integral_add (bi i) (ci i), ec, integral_indicator ms, integral_const_mul]

set_option maxHeartbeats 1700000 in
lemma weakTestZ (f : Graphon) (d : ℕ → SqZ → ℝ)
    (hd : ∀ i, Integrable (d i) μ01sq) (bd : ∀ i z, |d i z| ≤ 1)
    (hr : ∀ S T : Set UnitI, MeasurableSet S → MeasurableSet T →
      Tendsto (fun i => ∫ z in S ×ˢ T, d i z ∂μ01sq) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z, f.toFun z * d i z ∂μ01sq) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 3
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  have hn' := (div_lt_iff₀ hp).mp hn
  obtain ⟨b,be,bi,bt⟩ := approxZ d hd (weakSetsZ d hd bd hr) δ hp n
    f.toFun f.measurable (fun z => ⟨f.nonneg z, by linarith [f.le_one z]⟩)
  filter_upwards [Metric.tendsto_nhds.mp bt δ hp] with i hi
  have fi : Integrable (fun z => f.toFun z * d i z) μ01sq :=
    (hd i).bdd_mul f.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => show ‖f.toFun z‖ ≤ (1 : ℝ) by
        rw [Real.norm_eq_abs, abs_of_nonneg (f.nonneg z)]
        exact f.le_one z)
  rw [Real.dist_eq, sub_zero] at hi ⊢
  have h : |(∫ z, f.toFun z * d i z ∂μ01sq) - ∫ z, b z * d i z ∂μ01sq| ≤ δ := by
    rw [← integral_sub fi (bi i), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ _, δ ∂μ01sq := by
        refine integral_mono (fi.sub (bi i)).norm (integrable_const δ) (fun z => ?_)
        change ‖f.toFun z * d i z - b z * d i z‖ ≤ δ
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        exact (mul_le_mul (be z) (bd i z) (abs_nonneg _) hp.le).trans (mul_one _).le
      _ = δ := by simp
  rw [abs_le] at h
  rw [abs_lt] at hi ⊢
  unfold δ at *
  constructor <;> linarith

lemma scalarZ (p u : ℝ) : ipScalar p u = IpScalar p u := by
  unfold ipScalar IpScalar
  split_ifs <;> simp_all [mul_add]

set_option maxHeartbeats 1700000 in
lemma contScalarZ (p : ℝ) (hp : 0 < p) (hq : p < 1) : Continuous (IpScalar p) := by
  have h (b : ℝ) (hb : 0 < b) : Continuous (fun u : ℝ => u * Real.log (u / b)) := by
    have e : (fun u : ℝ => u * Real.log (u / b)) =
        fun u => u * Real.log u - u * Real.log b := by
      funext u
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.log_div hu hb.ne', mul_sub]
    rw [e]
    exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
  exact continuous_const.mul ((h p hp).add
    ((h (1-p) (sub_pos.mpr hq)).comp (continuous_const.sub continuous_id)))

noncomputable def avgZ (a : ℝ → ℝ) (f : Graphon) : ℝ :=
  ∫ z, a (f.toFun z) ∂μ01sq

lemma avgIntZ {a : ℝ → ℝ} (ha : Continuous a) (f : Graphon) :
    Integrable (fun z => a (f.toFun z)) μ01sq := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  exact Integrable.of_bound (ha.measurable.comp f.measurable).aestronglyMeasurable B
    (Eventually.of_forall fun z => hB _ ⟨f.nonneg z, f.le_one z⟩)

lemma avgRelabelZ (a : ℝ → ℝ) (f : Graphon) (σ : MPBij) :
    avgZ a (f.pullback σ) = avgZ a f :=
  σ.prod_mp.integral_comp (σ.equiv.prodCongr σ.equiv).measurableEmbedding
    (fun z => a (f.toFun z))

set_option maxHeartbeats 1700000 in
lemma uniformZ {a : ℝ → ℝ} (ha : Continuous a) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ I01, ∀ v ∈ I01,
      |a u - a v| ≤ ε + C * (u - v)^2 := by
  have hc : IsCompact I01 := isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous ha.continuousOn) ε he
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  let C := (2*B + 1) / δ^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun u hu v hv => ?_⟩
  by_cases h : dist u v < δ
  · have h' := hd u hu v hv h
    rw [Real.dist_eq] at h'
    exact h'.le.trans (le_add_of_nonneg_right (by positivity))
  · have h' := not_lt.mp h
    rw [Real.dist_eq] at h'
    have h2 : δ^2 ≤ (u-v)^2 := by simpa using pow_le_pow_left₀ hδ.le h' 2
    have h3 : 2*B + 1 ≤ C * (u-v)^2 := by
      have e : C * δ^2 = 2*B + 1 := div_mul_cancel₀ _ (by positivity)
      exact e.ge.trans (mul_le_mul_of_nonneg_left h2 hC.le)
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by linarith [hB u hu, hB v hv])

set_option maxHeartbeats 1700000 in
lemma avgComparisonZ {a : ℝ → ℝ} (ha : Continuous a) (f g : Graphon)
    (hs : avgZ (fun t => t^2) g ≤ avgZ (fun t => t^2) f)
    {ε C : ℝ} (hc : 0 < C)
    (hu : ∀ u ∈ I01, ∀ v ∈ I01, |a u - a v| ≤ ε + C * (u - v)^2)
    (σ : MPBij) :
    |avgZ a f - avgZ a g| ≤ ε + C * (2 *
      ∫ z, f.toFun z * (f.toFun z - (g.pullback σ).toFun z) ∂μ01sq) := by
  let b := g.pullback σ
  let q := fun t : ℝ => t^2
  have hq : Continuous q := continuous_id.pow 2
  let d := fun z => f.toFun z * (f.toFun z - b.toFun z)
  have di : Integrable d μ01sq :=
    (f.integrable_sub b).bdd_mul f.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => show ‖f.toFun z‖ ≤ (1 : ℝ) by
        rw [Real.norm_eq_abs, abs_of_nonneg (f.nonneg z)]
        exact f.le_one z)
  have si : Integrable (fun z => q (b.toFun z) - q (f.toFun z)) μ01sq :=
    (avgIntZ hq b).sub (avgIntZ hq f)
  have ti : Integrable (fun z => (q (b.toFun z) - q (f.toFun z)) + 2 * d z) μ01sq :=
    si.add (di.const_mul 2)
  have sb : avgZ q b ≤ avgZ q f := (avgRelabelZ q g σ).le.trans hs
  rw [← avgRelabelZ a g σ]
  unfold avgZ
  rw [← integral_sub (avgIntZ ha f) (avgIntZ ha b), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z, ε + C * ((q (b.toFun z) - q (f.toFun z)) + 2 * d z) ∂μ01sq := by
      refine integral_mono ((avgIntZ ha f).sub (avgIntZ ha b)).norm
        ((integrable_const ε).add (ti.const_mul C)) (fun z => ?_)
      change ‖a (f.toFun z) - a (b.toFun z)‖ ≤ _
      rw [Real.norm_eq_abs]
      refine (hu _ ⟨f.nonneg z,f.le_one z⟩ _ ⟨b.nonneg z,b.le_one z⟩).trans ?_
      dsimp only [q,d]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [integral_add (integrable_const ε) (ti.const_mul C), integral_const_mul,
        integral_add si (di.const_mul 2), integral_sub (avgIntZ hq b) (avgIntZ hq f),
        integral_const_mul]
      have e : (∫ _ : SqZ, ε ∂μ01sq) = ε := by simp
      rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_of_nonpos_left (sub_nonpos.mpr sb)) hc.le)

set_option maxHeartbeats 1700000 in
lemma avgOrientedZ {a : ℝ → ℝ} (ha : Continuous a) (f g : Graphon)
    (hs : avgZ (fun t => t^2) g ≤ avgZ (fun t => t^2) f)
    (hz : cutMetric f g = 0) : avgZ a f = avgZ a g := by
  have he (i : ℕ) : ∃ σ : MPBij, cutDist f (g.pullback σ) < 1 / ((i : ℝ) + 1) := by
    obtain ⟨r,⟨σ,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (cutMetric_set_nonempty f g)
      (show cutMetric f g < 1 / ((i : ℝ) + 1) by rw [hz]; positivity)
    exact ⟨σ,hr⟩
  choose σ hσ using he
  let b := fun i => g.pullback (σ i)
  let d := fun i z => f.toFun z - (b i).toFun z
  have bd : ∀ i z, |d i z| ≤ 1 := by
    intro i z
    unfold d
    rw [abs_le]
    constructor <;> linarith [f.nonneg z, f.le_one z, (b i).nonneg z, (b i).le_one z]
  have hr : ∀ S T : Set UnitI, MeasurableSet S → MeasurableSet T →
      Tendsto (fun i => ∫ z in S ×ˢ T, d i z ∂μ01sq) atTop (𝓝 0) := by
    intro S T hS hT
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)] with i hi
    rw [Real.dist_eq, sub_zero]
    exact lt_trans (lt_of_le_of_lt (abs_setIntegral_sub_le_cutDist f (b i) hS hT) (hσ i)) hi
  have ht := weakTestZ f d (fun i => f.integrable_sub (b i)) bd hr
  suffices h : |avgZ a f - avgZ a g| ≤ 0 from
    sub_eq_zero.mp (abs_nonpos_iff.mp h)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨C,hc,hu⟩ := uniformZ ha (half_pos hε)
  have ht' := ((ht.const_mul 2).const_mul C)
  rw [mul_zero, mul_zero] at ht'
  obtain ⟨i,hi⟩ := (ht'.eventually (gt_mem_nhds (half_pos hε))).exists
  refine lt_of_le_of_lt (avgComparisonZ ha f g hs hc hu (σ i)) ?_
  rw [zero_add]
  calc
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt le_rfl hi
    _ = ε := add_halves ε

lemma avgEqZ {a : ℝ → ℝ} (ha : Continuous a) (f g : Graphon)
    (h : toQuot f = toQuot g) : avgZ a f = avgZ a g := by
  rw [← dist_eq_zero, qdist] at h
  rcases le_total (avgZ (fun t => t^2) g) (avgZ (fun t => t^2) f) with h'|h'
  · exact avgOrientedZ ha f g h' h
  · exact (avgOrientedZ ha g f h' ((cutMetric_symm g f).trans h)).symm

lemma ipAvgZ (p : ℝ) (f : Graphon) :
    Audit.A2945s2.IpGraphon p (rawZ f) = avgZ (IpScalar p) f := by
  have h := coordMP.integral_comp coordEmb
    (fun z => IpScalar p (extendToReal (rawZ f) z.1 z.2))
  simp only [Function.comp_apply, extRaw] at h
  exact h.symm

lemma ipQAvgZ (p : ℝ) (x : GraphonQuot) :
    IpQuot p x = avgZ (IpScalar p) x.out := by
  simp only [IpQuot, Audit.A2945.IpGraphon, scalarZ, avgZ]

set_option maxHeartbeats 1700000 in
lemma ipEqZ (p : ℝ) (hp : 0 < p) (hq : p < 1) (x : GraphonQuot) :
    IpTilde p (eqvZ x) = IpQuot p x := by
  have e : {r : ℝ | ∃ h ∈ (eqvZ x).val, r = Audit.A2945s2.IpGraphon p h} =
      {IpQuot p x} := by
    ext r
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨f,rfl⟩ := liftW (a := a) ha.1
      rw [Set.mem_singleton_iff, ipAvgZ, ipQAvgZ]
      exact avgEqZ (contScalarZ p hp hq) f x.out
        (((inEqv f x).mp ha).trans (qout x).symm)
    · rintro (rfl : r = IpQuot p x)
      exact ⟨_,(inEqv _ x).mpr (qout x),(ipQAvgZ p x).trans (ipAvgZ _ _).symm⟩
  rw [IpTilde, e, csInf_singleton]

abbrev PairsZ (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

set_option maxHeartbeats 1700000 in
lemma pairCardZ (n : ℕ) : Fintype.card (PairsZ n) = n.choose 2 := by
  let s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2)
  let t := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.2 < e.1)
  have es : Fintype.card (PairsZ n) = s.card := by
    exact Fintype.card_subtype _
  have et : s.card = t.card := by
    apply Finset.card_bij (fun e _ => e.swap)
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    · intro e he f hf h
      exact Prod.swap_injective h
    · intro e he
      exact ⟨e.swap, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun _ he hf =>
    (Finset.mem_filter.mp he).2.not_ge (Finset.mem_filter.mp hf).2.le
  let d := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 = e.2)
  have ed : d.card = n := by
    refine Eq.trans ?_ (show (Finset.univ : Finset (Fin n)).card = n by
      rw [Finset.card_univ, Fintype.card_fin])
    apply Finset.card_bij (fun e _ => e.1)
    · exact fun _ _ => Finset.mem_univ _
    · intro e he f hf h
      exact Prod.ext h (((Finset.mem_filter.mp he).2.symm.trans h).trans
        (Finset.mem_filter.mp hf).2)
    · intro i _
      exact ⟨(i,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  have eu : s ∪ t ∪ d = Finset.univ := by
    ext e
    simp only [s,t,d,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    rcases lt_trichotomy e.1 e.2 with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hu : Disjoint (s ∪ t) d := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    have h := (Finset.mem_filter.mp hf).2
    rcases Finset.mem_union.mp he with h'|h'
    · exact (Finset.mem_filter.mp h').2.ne h
    · exact (Finset.mem_filter.mp h').2.ne h.symm
  have hc := Finset.card_union_of_disjoint hu
  rw [eu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.card_union_of_disjoint hd, ed, ← et] at hc
  rw [es, Nat.choose_two_right, Nat.mul_sub, Nat.mul_one]
  omega

lemma cfgAdjZ {n : ℕ} (ω : Config n) (e : PairsZ n) :
    (graphOfConfig n ω).Adj e.val.1 e.val.2 ↔ ω e = true := by
  change (e.val.1 ≠ e.val.2 ∧ ((∃ h : e.val.1 < e.val.2, ω ⟨_,h⟩ = true) ∨
    (∃ h : e.val.2 < e.val.1, ω ⟨_,h⟩ = true))) ↔ _
  constructor
  · rintro ⟨_,⟨h,h'⟩ | ⟨h,h'⟩⟩
    · exact h'
    · exact (e.property.not_ge h.le).elim
  · intro h
    exact ⟨e.property.ne, Or.inl ⟨e.property,h⟩⟩

set_option maxHeartbeats 1700000 in
noncomputable def cfgEquivZ (n : ℕ) : Config n ≃ SimpleGraph (Fin n) :=
  Equiv.ofBijective (graphOfConfig n) (by
    classical
    constructor
    · intro u v h
      funext e
      apply Bool.eq_iff_iff.mpr
      rw [← cfgAdjZ, ← cfgAdjZ, h]
    · intro G
      let ω : Config n := fun e => decide (G.Adj e.val.1 e.val.2)
      have h (i j : Fin n) (hij : i < j) :
          (graphOfConfig n ω).Adj i j ↔ G.Adj i j :=
        (cfgAdjZ ω ⟨(i,j),hij⟩).trans decide_eq_true_iff
      refine ⟨ω,?_⟩
      ext i j
      rcases lt_trichotomy i j with hij|hij|hij
      · exact h i j hij
      · subst j
        simp
      · exact ((graphOfConfig n ω).adj_comm i j).trans ((h j i hij).trans (G.adj_comm j i)))

set_option maxHeartbeats 1700000 in
lemma countZ {n : ℕ} (ω : Config n) :
    (Finset.univ.filter (fun e => ω e = true)).card = edgeCount (graphOfConfig n ω) := by
  classical
  letI : DecidablePred (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ (graphOfConfig n ω).Adj e.1 e.2) := Classical.decPred _
  unfold edgeCount
  try dsimp only
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property,
      (cfgAdjZ ω e).mpr (Finset.mem_filter.mp he).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨_,h,h'⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e,h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cfgAdjZ ω ⟨e,h⟩).mp h'⟩,rfl⟩

set_option maxHeartbeats 1700000 in
lemma weightZ {n : ℕ} (p : ℝ) (ω : Config n) :
    Audit.A2945s2.erWeight n p ω = Audit.A2945.erWeight p (graphOfConfig n ω) := by
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun e => ω e = true)
  rw [Finset.card_univ, pairCardZ, countZ] at hc
  have e : (Finset.univ.filter (fun e => ¬ω e = true)).card =
      n.choose 2 - edgeCount (graphOfConfig n ω) := by omega
  unfold Audit.A2945s2.erWeight Audit.A2945.erWeight
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => ω e = true)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun e => ω e = true),
      if ω i = true then p else 1-p) =
      ∏ _i ∈ Finset.univ.filter (fun e => ω e = true), p :=
    Finset.prod_congr rfl (fun i hi => if_pos (Finset.mem_filter.mp hi).2)
  have h2 : (∏ i ∈ Finset.univ.filter (fun e => ¬ω e = true),
      if ω i = true then p else 1-p) =
      ∏ _i ∈ Finset.univ.filter (fun e => ¬ω e = true), (1-p) :=
    Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2)
  rw [h1, h2, Finset.prod_const, Finset.prod_const, countZ, e]

set_option maxHeartbeats 1700000 in
lemma graphZ {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphonOfGraph n G = rawZ (graphToGraphon G) := by
  classical
  funext x y
  simp only [graphonOfGraph, Set.indicator_apply, rawZ, graphToGraphon]
  refine if_congr ?_ rfl rfl
  simp only [graphonOfGraphSet, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨i,j,h⟩
    by_cases hij : G.Adj i j ∨ G.Adj j i
    · simp only [if_pos hij, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc] at h
      exact ⟨i,j,h.1.1,h.1.2,h.2.1,h.2.2,hij.elim id (fun a => a.symm)⟩
    · simp only [if_neg hij, Set.notMem_empty] at h
  · rintro ⟨i,j,h1,h2,h3,h4,h⟩
    refine ⟨i,j,?_⟩
    rw [if_pos (show G.Adj i j ∨ G.Adj j i from Or.inl h)]
    exact ⟨⟨h1,h2⟩,h3,h4⟩

noncomputable def pointZ {n : ℕ} (G : SimpleGraph (Fin n)) :=
  toQuot (graphToGraphon G)

lemma cfgPointZ {n : ℕ} (ω : Config n) :
    tildeGraphOfConfig n ω = eqvZ (pointZ (graphOfConfig n ω)) := by
  rw [pointZ, eqvQ]
  exact Subtype.ext (congrArg tau (graphZ _))

instance borelZ : BorelSpace ↥Wtilde := ⟨rfl⟩

instance singleZ : MeasurableSingletonClass ↥Wtilde where
  measurableSet_singleton x := by
    have e : ({x} : Set ↥Wtilde) = homeZ.symm ⁻¹' {homeZ.symm x} := by
      ext y
      exact homeZ.symm.injective.eq_iff.symm
    rw [e]
    exact (isClosed_singleton.preimage homeZ.symm.continuous).measurableSet

set_option maxHeartbeats 1700000 in
lemma atomicZ {α : Type} (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : α → ↥Wtilde) (F : Set ↥Wtilde) (φ : ↥Wtilde → ℝ) (s : Finset α) :
    let μ : Measure ↥Wtilde := ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)
    IntegrableOn φ F μ ∧ (∫ z in F, φ z ∂μ) =
      ∑ i ∈ s, F.indicator (fun z => w i * φ z) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | @insert i s hi ih =>
    let ν : Measure ↥Wtilde := ENNReal.ofReal (w i) • Measure.dirac (x i)
    have hν : IntegrableOn φ F ν ∧
        (∫ z in F, φ z ∂ν) = F.indicator (fun z => w i * φ z) (x i) := by
      unfold IntegrableOn ν
      rw [Measure.restrict_smul]
      by_cases h : x i ∈ F
      · have he : (Measure.dirac (x i)).restrict F = Measure.dirac (x i) := by
          ext S hS
          rw [Measure.restrict_apply hS, Measure.dirac_apply, Measure.dirac_apply]
          simp only [indicator_apply, mem_inter_iff, h, and_true]
        rw [he, indicator_of_mem h, integral_smul_measure,
          integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw i)]
        refine ⟨Integrable.smul_measure ?_ ENNReal.ofReal_ne_top,rfl⟩
        apply integrable_dirac <;> simp
      · have he : (Measure.dirac (x i)).restrict F = 0 := by
          ext S hS
          rw [Measure.restrict_apply hS, Measure.dirac_apply]
          change (S ∩ F).indicator (fun _ => (1 : ENNReal)) (x i) = 0
          exact indicator_of_notMem (show x i ∉ S ∩ F from fun hm => h hm.2) _
        rw [he, smul_zero, indicator_of_notMem h]
        simp
    try dsimp only at ih ⊢
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    unfold IntegrableOn at *
    rw [Measure.restrict_add]
    exact ⟨hν.1.add_measure ih.1,(integral_add_measure hν.1 ih.1).trans
      (congrArg₂ (· + ·) hν.2 ih.2)⟩

set_option maxHeartbeats 1700000 in
lemma expSumZ (n : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (F : Set GraphonQuot) (φ : ↥Wtilde → ℝ) :
    (∫ z in eqvZ '' F, φ z ∂erMeasureWtilde n p) =
      letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
      ∑ G : SimpleGraph (Fin n), F.indicator
        (fun z => Audit.A2945.erWeight p G * φ (eqvZ z)) (pointZ G) := by
  classical
  have hw : ∀ ω, 0 ≤ Audit.A2945s2.erWeight n p ω := by
    intro ω
    rw [weightZ, Audit.A2945.erWeight]
    exact mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hq.le) _)
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  unfold erMeasureWtilde
  rw [(atomicZ (Audit.A2945s2.erWeight n p) hw (tildeGraphOfConfig n) (eqvZ '' F) φ Finset.univ).2]
  refine Eq.trans ?_ ((cfgEquivZ n).sum_comp
    (fun G => F.indicator (fun z => Audit.A2945.erWeight p G * φ (eqvZ z))
      (pointZ G)))
  apply Finset.sum_congr rfl
  intro ω _
  rw [weightZ, cfgPointZ]
  change _ = F.indicator (fun z => Audit.A2945.erWeight p (graphOfConfig n ω) *
    φ (eqvZ z)) (pointZ (graphOfConfig n ω))
  simp only [indicator_apply, eqvZ.injective.mem_set_image]

set_option maxHeartbeats 1700000 in
lemma probZ (n : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (F : Set GraphonQuot) :
    (erMeasureWtilde n p (eqvZ '' F)).toReal =
      erProb n p {G | pointZ G ∈ F} := by
  have h := expSumZ n p hp hq F (fun _ => 1)
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h
  exact h.trans (by
    classical
    unfold erProb
    try dsimp only
    apply Finset.sum_congr rfl
    intro G _
    simp [Set.indicator_apply])

set_option maxHeartbeats 1700000 in
lemma condZ (n : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (F : Set GraphonQuot) (φ : ↥Wtilde → ℝ)
    (g : BoundedContinuousFunction GraphonQuot ℝ) (hg : ∀ z, φ (eqvZ z) = g z) :
    (∫ z, φ z ∂condERMeasureWtilde n p (eqvZ '' F)) = condExpect n p F g := by
  classical
  rw [condERMeasureWtilde, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    probZ n p hp hq, expSumZ n p hp hq, inv_mul_eq_div]
  unfold condExpect
  try dsimp only
  refine congrArg₂ (· / ·) ?_ rfl
  apply Finset.sum_congr rfl
  intro G _
  simp [Set.indicator_apply, hg, pointZ]

lemma ipImageZ (p : ℝ) (hp : 0 < p) (hq : p < 1) (F : Set GraphonQuot) :
    IpTilde p '' (eqvZ '' F) = IpQuot p '' F := by
  rw [image_image]
  simp only [ipEqZ p hp hq]

set_option maxHeartbeats 1700000 in
lemma minZ (p : ℝ) (hp : 0 < p) (hq : p < 1) (F : Set GraphonQuot) :
    minimizers p (eqvZ '' F) = eqvZ '' minimizersQuot p F := by
  have hb : BddBelow (IpQuot p '' F) := by
    have hc := contScalarZ p hp hq
    obtain ⟨B,hB⟩ := (show IsCompact I01 from isCompact_Icc).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨-B,?_⟩
    rintro _ ⟨x,_,rfl⟩
    rw [ipQAvgZ]
    calc
      -B = ∫ _ : SqZ, -B ∂μ01sq := by simp
      _ ≤ _ := by
        apply integral_mono (integrable_const _) (avgIntZ hc x.out)
        intro z
        have h := hB _ ⟨x.out.nonneg z,x.out.le_one z⟩
        rw [Real.norm_eq_abs, abs_le] at h
        exact h.1
  ext y
  obtain ⟨x,rfl⟩ := eqvZ.surjective y
  rw [eqvZ.injective.mem_set_image]
  constructor
  · rintro ⟨hx,h⟩
    have hx' := eqvZ.injective.mem_set_image.mp hx
    refine ⟨hx', le_antisymm (le_csInf ⟨_,x,hx',rfl⟩ ?_) (csInf_le hb ⟨x,hx',rfl⟩)⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [← ipEqZ p hp hq, ← ipEqZ p hp hq]
    exact h _ (mem_image_of_mem _ hz)
  · rintro ⟨hx,h⟩
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [ipEqZ p hp hq, ipEqZ p hp hq,h]
    exact csInf_le hb ⟨z,hz,rfl⟩

lemma setDistZ (x : GraphonQuot) (F : Set GraphonQuot) :
    distToSet (eqvZ x) (eqvZ '' F) = Metric.infDist x F := by
  rw [distToSet, Metric.infDist_eq_iInf]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨⟨z,hz⟩,(deltaZ x z).symm⟩
  · rintro ⟨⟨z,hz⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ hz,(deltaZ x z).symm⟩

lemma eventZ (ε : ℝ) (F M : Set GraphonQuot) :
    {y | ε ≤ distToSet y (eqvZ '' M)} ∩ (eqvZ '' F) =
      eqvZ '' {x ∈ F | ε ≤ Metric.infDist x M} := by
  ext y
  obtain ⟨x,rfl⟩ := eqvZ.surjective y
  simp only [mem_inter_iff, mem_setOf_eq, eqvZ.injective.mem_set_image, setDistZ,
    and_comm]

lemma probMonoZ (n : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (A B : Set (SimpleGraph (Fin n))) (h : A ⊆ B) : erProb n p A ≤ erProb n p B := by
  classical
  unfold erProb
  try dsimp only
  apply Finset.sum_le_sum
  intro G _
  have hw : 0 ≤ Audit.A2945.erWeight p G := mul_nonneg (pow_nonneg hp.le _)
    (pow_nonneg (sub_nonneg.mpr hq.le) _)
  by_cases ha : G ∈ A
  · simp [ha, h ha]
  · simp only [if_neg ha]
    split <;> first | exact hw | exact le_rfl

set_option maxHeartbeats 1700000 in
lemma tailZ (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (F M : Set GraphonQuot) (ε C : ℝ) :
    (∀ n : ℕ, 1 ≤ n → 0 < erProb n p {G | pointZ G ∈ F} →
      erProb n p {G | ε ≤ Metric.infDist (pointZ G) M ∧ pointZ G ∈ F} /
      erProb n p {G | pointZ G ∈ F} ≤ Real.exp (-C * (n : ℝ)^2)) ↔
    (∀ n : ℕ, (erMeasureWtilde n p
      ({y | ε ≤ distToSet y (eqvZ '' M)} ∩ (eqvZ '' F))).toReal /
      (erMeasureWtilde n p (eqvZ '' F)).toReal ≤ Real.exp (-C * (n : ℝ)^2)) := by
  have he : {y | ε ≤ distToSet y (eqvZ '' M)} ∩ (eqvZ '' F) =
      eqvZ '' {x | ε ≤ Metric.infDist x M ∧ x ∈ F} := by
    rw [eventZ]
    simp only [and_comm]
  simp only [he, probZ _ p hp hq, mem_setOf_eq]
  constructor
  · intro h n
    have hn : 0 ≤ erProb n p {G | pointZ G ∈ F} :=
      by rw [← probZ n p hp hq F]; exact ENNReal.toReal_nonneg
    rcases hn.eq_or_lt with hz|hz
    · rw [← hz, div_zero]
      exact (Real.exp_pos _).le
    cases n with
    | zero =>
      rw [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero]
      apply (div_le_iff₀ hz).mpr
      rw [one_mul]
      apply probMonoZ 0 p hp hq
      exact fun _ h => h.2
    | succ n => exact h _ (Nat.succ_pos n) hz
  · exact fun h n _ _ => h n

set_option maxHeartbeats 1700000 in
lemma limitZ (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (F M : Set GraphonQuot) :
    (∀ x : GraphonQuot, M = {x} → ∀ g : BoundedContinuousFunction GraphonQuot ℝ,
      Tendsto (fun n => condExpect n p F g) atTop (𝓝 (g x))) ↔
    (∀ y : ↥Wtilde, eqvZ '' M = {y} →
      ∀ φ : ↥Wtilde → ℝ, Continuous φ → (∃ B : ℝ, ∀ z, |φ z| ≤ B) →
      Tendsto (fun n => ∫ z, φ z ∂condERMeasureWtilde n p (eqvZ '' F))
        atTop (𝓝 (φ y))) := by
  constructor
  · intro h y hy φ hc hb
    obtain ⟨x,rfl⟩ := eqvZ.surjective y
    have hx : M = {x} := by
      ext z
      rw [← eqvZ.injective.mem_set_image, hy, mem_singleton_iff,
        eqvZ.injective.eq_iff, mem_singleton_iff]
    obtain ⟨B,hB⟩ := hb
    let g : BoundedContinuousFunction GraphonQuot ℝ :=
      ⟨⟨φ ∘ homeZ, hc.comp homeZ.continuous⟩, 2 * B, by
        intro u v
        change dist (φ (homeZ u)) (φ (homeZ v)) ≤ 2 * B
        rw [Real.dist_eq]
        have hu := abs_le.mp (hB (homeZ u))
        have hv := abs_le.mp (hB (homeZ v))
        rw [abs_le]
        constructor <;> linarith⟩
    have et (n : ℕ) := condZ n p hp hq F φ g (fun _ => rfl)
    simp only [et]
    exact h x hx g
  · intro h x hx g
    have hy : eqvZ '' M = {eqvZ x} := by rw [hx, image_singleton]
    let φ := fun y => g (homeZ.symm y)
    have hg (z) : φ (eqvZ z) = g z := congrArg g (eqvZ.symm_apply_apply z)
    have hb : ∃ B : ℝ, ∀ z, |φ z| ≤ B :=
      ⟨‖g‖,fun z => by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm _⟩
    have ht := h _ hy φ (g.continuous.comp homeZ.symm.continuous) hb
    have et (n : ℕ) := condZ n p hp hq F φ g hg
    simp only [et, hg] at ht
    exact ht

set_option maxHeartbeats 1700000 in
theorem solution : Audit.A2945.claim_2 ↔ Audit.A2945s2.claim_1 := by
  unfold Audit.A2945.claim_2 Audit.A2945s2.claim_1
  refine forall_congr' fun p => imp_congr_right fun hp => imp_congr_right fun hq => ?_
  have transport {P : Set GraphonQuot → Prop} {Q : Set ↥Wtilde → Prop}
      (h : ∀ F, P F ↔ Q (eqvZ '' F)) : (∀ F, P F) ↔ ∀ S, Q S := by
    constructor
    · intro a S
      have b := (h (eqvZ ⁻¹' S)).mp (a _)
      rwa [eqvZ.image_preimage] at b
    · exact fun b F => (h F).mpr (b _)
  refine transport (fun F => ?_)
  have back (S : Set GraphonQuot) : eqvZ '' S = homeZ.symm ⁻¹' S := by
    ext y
    obtain ⟨z,rfl⟩ := eqvZ.surjective y
    change eqvZ z ∈ eqvZ '' S ↔ eqvZ.symm (eqvZ z) ∈ S
    rw [eqvZ.injective.mem_set_image, Equiv.symm_apply_apply]
  have closed : IsClosed (eqvZ '' F) ↔ IsClosed F := by
    constructor
    · intro h
      have h' := h.preimage homeZ.continuous
      change IsClosed (eqvZ ⁻¹' (eqvZ '' F)) at h'
      rwa [preimage_image_eq _ eqvZ.injective] at h'
    · intro h
      rw [back]
      exact h.preimage homeZ.symm.continuous
  have hi : interior (eqvZ '' F) = eqvZ '' interior F := by
    apply Set.Subset.antisymm
    · have h : eqvZ ⁻¹' interior (eqvZ '' F) ⊆ interior F := by
        apply interior_maximal _ (show IsOpen (eqvZ ⁻¹' interior (eqvZ '' F)) from
          isOpen_interior.preimage homeZ.continuous)
        intro z hz
        exact eqvZ.injective.mem_set_image.mp
          (interior_subset (show eqvZ z ∈ interior (eqvZ '' F) from hz))
      intro y hy
      obtain ⟨z,rfl⟩ := eqvZ.surjective y
      exact mem_image_of_mem _ (h (show z ∈ eqvZ ⁻¹' interior (eqvZ '' F) from hy))
    · apply interior_maximal (image_mono interior_subset)
      rw [back]
      exact isOpen_interior.preimage homeZ.symm.continuous
  have hc (S : Set GraphonQuot) : IsCompact (eqvZ '' S) ↔ IsCompact S := by
    constructor
    · intro h
      have h' := h.image homeZ.symm.continuous
      change IsCompact (eqvZ.symm '' (eqvZ '' S)) at h'
      have e : eqvZ.symm '' (eqvZ '' S) = S := by
        ext x
        constructor
        · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
          rwa [Equiv.symm_apply_apply]
        · exact fun hx => ⟨_,mem_image_of_mem _ hx,eqvZ.symm_apply_apply x⟩
      rwa [e] at h'
    · exact fun h => h.image homeZ.continuous
  simp only [closed, hi, ipImageZ p hp hq, minZ p hp hq F,
    Set.image_nonempty, hc]
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (limitZ p hp hq F _)))
  exact forall_congr' fun ε => imp_congr_right fun _ =>
    exists_congr fun C => and_congr Iff.rfl (tailZ p hp hq F _ ε C)

end Sub.S2945s2
