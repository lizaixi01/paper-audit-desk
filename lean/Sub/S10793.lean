import Audit.A3307
import Audit.A3307s33
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Ultrafilter

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10793

open Audit.A3307 Audit.A3307s33 Filter MeasureTheory Topology
open scoped Classical ENNReal
private def J (n : ℕ) : PosNat := ⟨n+1, Nat.succ_pos _⟩
private def predJ (i : PosNat) : ℕ := i.val - 1
private theorem jpred (i : PosNat) : J (predJ i) = i :=
  Subtype.ext (Nat.sub_add_cancel i.property)
private def pullSeq (Φ : PosNat → Finset PosNat) : W N := fun n => Φ (J n)

private theorem tailJ (P : PosNat → Prop) :
    (∀ᶠ n : ℕ in atTop, P (J n)) ↔ ∃ i : PosNat, ∀ j : PosNat, i.val ≤ j.val → P j := by
  rw [eventually_atTop]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨J n,fun j hj => ?_⟩
    have hh : n ≤ predJ j := by
      change n+1 ≤ j.val at hj
      unfold predJ
      omega
    simpa only [jpred] using h (predJ j) hh
  · rintro ⟨i,h⟩
    exact ⟨i.val,fun n hn => h (J n) (hn.trans (Nat.le_succ _))⟩

private theorem swapJ {X : Type} [d : DecidableEq X] (S : Finset X) (T : X → X) :
    gapSet S (@Finset.image X X (fun a b => Classical.propDecidable (a=b)) T S) =
    ((((S.image T \ S) ∪ (S \ S.image T)).card : ℝ) / S.card) := by
  have ed : (fun a b : X => Classical.propDecidable (a = b)) = d :=
    Subsingleton.elim _ _
  unfold gapSet
  rw [ed,Finset.union_comm]

private theorem folJ (Φ : PosNat → Finset PosNat) : fol (pullSeq Φ) ↔ IsFolner Φ := by
  have shiftBridge (n : ℕ) (m : PosNat) :
      dist (gapSet (pullSeq Φ n) (@Finset.image N N (fun a b => Classical.propDecidable (a=b)) (fun i : N => i + (show N from m)) (pullSeq Φ n))) (0:ℝ) =
        ((symmDiffFinset (shiftedFinset (Φ (J n)) m) (Φ (J n))).card : ℝ) / (Φ (J n)).card := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold gapSet; positivity)]
    exact swapJ (Φ (J n)) (fun i => posAdd i m)
  constructor
  · rintro ⟨hp,hs⟩
    refine ⟨fun j => ?_,fun m ε h => ?_⟩
    · have u : 0 < (Φ (J (predJ j))).card := Finset.card_pos.mpr (hp (predJ j))
      simpa only [jpred] using u
    · apply (tailJ (fun j => ((symmDiffFinset (shiftedFinset (Φ j) m) (Φ j)).card : ℝ) /
          (Φ j).card < ε)).mp
      have z := Metric.tendsto_nhds.mp (hs m) ε h
      exact z.mono fun n hn => (shiftBridge n m) ▸ hn
  · rintro ⟨hp,hs⟩
    refine ⟨fun n => Finset.card_pos.mp (hp (J n)),fun m => Metric.tendsto_nhds.mpr ?_⟩
    intro ε h
    have z := (tailJ (fun j => ((symmDiffFinset (shiftedFinset (Φ j) m) (Φ j)).card : ℝ) /
          (Φ j).card < ε)).mpr (hs m ε h)
    exact z.mono fun n hn => (congrArg (fun v : ℝ => v < ε) (shiftBridge n m)).mpr hn

private theorem densityJ (Φ : PosNat → Finset PosNat) (A : Set PosNat) :
    upper (pullSeq Φ) A = upperDensity Φ A := by
  change sInf {r : ℝ | ∀ᶠ n : ℕ in atTop, densityRatio Φ A (J n) ≤ r} = _
  unfold upperDensity
  congr 1
  ext r
  exact tailJ (fun j => densityRatio Φ A j ≤ r)

local instance ulMeas : MeasurableSpace (U N) := borel _
local instance ulBorel : BorelSpace (U N) := ⟨rfl⟩
local instance bpBorel : BorelSpace BetaPoint := ⟨rfl⟩

private def pack : U N ≃ₜ BetaPoint where
  toFun p := ⟨p⟩
  invFun p := p.ultra
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨A,rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨A,rfl⟩
  continuous_invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨A,rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨A,rfl⟩

private theorem essJ (Φ : PosNat → Finset PosNat) :
    {p | ess (pullSeq Φ) p} = pack ⁻¹' essSet Φ := by
  ext p
  change (∀ A : Set N, A ∈ p → 0 < upper (pullSeq Φ) A) ↔
    ∀ A : Set PosNat, A ∈ p → 0 < upperDensity Φ A
  refine forall_congr' fun A => ?_
  change (A ∈ p → 0 < upper (pullSeq Φ) A) ↔ (A ∈ p → 0 < upperDensity Φ A)
  exact imp_congr_right fun _ => iff_of_eq (congrArg (fun x : ℝ => 0 < x) (densityJ Φ A))

local instance bpT2 : T2Space BetaPoint := pack.symm.isEmbedding.t2Space

private theorem regIn {μ : Measure BetaPoint} (h : IsRadonProbabilityMeasure μ) :
    IsProbabilityMeasure μ ∧ Measure.Regular μ := by
  have hp : IsProbabilityMeasure μ := ⟨h.1⟩
  have outer : μ.OuterRegular := by
    constructor
    intro A ma r hr
    rw [(h.2 A ma).2] at hr
    obtain ⟨t,⟨U,op,su,rfl⟩,ht⟩ := sInf_lt_iff.mp hr
    exact ⟨U,su,op,ht⟩
  refine ⟨hp,Measure.Regular.mk ?_⟩
  intro U hu r hr
  rw [(h.2 U hu.measurableSet).1] at hr
  obtain ⟨t,⟨K,cp,su,rfl⟩,ht⟩ := lt_sSup_iff.mp hr
  exact ⟨K,su,cp,ht⟩

private theorem regOut (μ : Measure BetaPoint) [IsProbabilityMeasure μ] [μ.Regular] :
    IsRadonProbabilityMeasure μ := by
  refine ⟨measure_univ,fun S hs => ⟨?_,?_⟩⟩
  · apply le_antisymm
    · apply le_of_forall_lt_imp_le_of_dense
      intro t ht
      obtain ⟨K,hk,hc,hl⟩ := hs.exists_lt_isCompact_of_ne_top (measure_ne_top μ S) ht
      exact hl.le.trans (le_sSup ⟨K,hc,hk,rfl⟩)
    · apply sSup_le
      rintro t ⟨K,_,sub,rfl⟩
      exact measure_mono sub
  · apply le_antisymm
    · apply le_sInf
      rintro t ⟨U,_,su,rfl⟩
      exact measure_mono su
    · apply le_of_forall_gt_imp_ge_of_dense
      intro t ht
      obtain ⟨V,hv,op,lt⟩ := S.exists_isOpen_lt_of_lt t ht
      apply le_trans _ lt.le
      exact sInf_le ⟨V,op,hv,rfl⟩

private theorem massJ (Φ : PosNat → Finset PosNat) (f : BetaPoint → ℝ) (_hf : Continuous f)
    (n : ℕ) : (∫ y, f y ∂muN Φ (J n)) =
      avgR (pullSeq Φ) (fun i => f (pack (pure i))) n := by
  unfold muN pointMass
  rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  rw [mul_comm,← div_eq_mul_inv]
  rfl

private def hasLimit (Φ : PosNat → Finset PosNat) (μ : Measure BetaPoint) : Prop :=
  ∃ p : U ℕ, free p ∧ ∀ f : BetaPoint → ℝ, Continuous f →
    Tendsto (fun n => ∫ y, f y ∂muN Φ (J n)) p.toFilter (𝓝 (∫ y, f y ∂μ))

private theorem clusterJ (Φ : PosNat → Finset PosNat) (μ : Measure BetaPoint) :
    IsWeakStarAccumulation Φ μ ↔ hasLimit Φ μ := by
  constructor
  · intro h
    let D := Finset (BetaPoint → ℝ) × ℕ
    have chooseIdx (d : D) : ∃ n : ℕ, d.2 ≤ n ∧ ∀ f ∈ d.1, Continuous f →
        |(∫ y, f y ∂μ) - ∫ y, f y ∂muN Φ (J n)| < 1/((d.2:ℝ)+1) := by
      obtain ⟨i,hi,q⟩ := h (d.1.filter Continuous) (fun _ hf => (Finset.mem_filter.mp hf).2)
        _ (by positivity : 0 < 1/((d.2:ℝ)+1)) (J d.2)
      refine ⟨predJ i,?_,fun f hf cf => ?_⟩
      · change d.2+1 ≤ i.val at hi
        unfold predJ
        omega
      · rw [jpred]
        exact q f (Finset.mem_filter.mpr ⟨hf,cf⟩)
    choose n hn lim using chooseIdx
    obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter D)
    have goes : Tendsto n u.toFilter atTop := by
      apply tendsto_atTop.mpr
      intro k
      exact ((eventually_ge_atTop (α:=D) (∅,k)).filter_mono hu).mono
        fun d hd => (show k ≤ d.2 from hd.2).trans (hn d)
    refine ⟨u.map n,(show map n u.toFilter ≤ atTop from goes).trans atTop_le_cofinite,fun f hf => ?_⟩
    rw [Ultrafilter.coe_map,tendsto_map'_iff,Metric.tendsto_nhds]
    intro ε he
    obtain ⟨K,hK⟩ := exists_nat_one_div_lt he
    apply ((eventually_ge_atTop (α:=D) ({f},K)).filter_mono hu).mono
    intro d hd
    have hf' : f ∈ d.1 := hd.1 (Finset.mem_singleton_self f)
    have hk : (K:ℝ) ≤ d.2 := Nat.cast_le.mpr hd.2
    rw [Function.comp_apply,dist_comm,Real.dist_eq]
    exact (lim d f hf' hf).trans_le
      ((one_div_le_one_div_of_le (by positivity) (add_le_add hk le_rfl)).trans hK.le)
  · rintro ⟨p,hp,h⟩ F hf ε he i
    have bound : ∀ᶠ n in p.toFilter, ∀ f ∈ F,
        |(∫ y, f y ∂μ) - ∫ y, f y ∂muN Φ (J n)| < ε := by
      apply (eventually_all_finset F).mpr
      intro f hF
      apply (Metric.tendsto_nhds.mp (h f (hf f hF)) ε he).mono
      intro n hn
      rw [dist_comm,Real.dist_eq] at hn
      exact hn
    have late : p.toFilter ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hp
    obtain ⟨n,hn,hh⟩ := (((eventually_ge_atTop i.val).filter_mono late).and bound).exists
    exact ⟨J n,hn.trans (Nat.le_succ _),hh⟩

private theorem essPre (Φ : PosNat → Finset PosNat) :
    pack.symm ⁻¹' {p | ess (pullSeq Φ) p} = essSet Φ := by
  rw [essJ]
  ext p
  simp only [Set.mem_preimage,Homeomorph.apply_symm_apply]

private theorem measureJ (Φ : PosNat → Finset PosNat) :
    measured (pullSeq Φ) {p | ess (pullSeq Φ) p} true ↔
      phiAlmostEverywhere Φ (essSet Φ) := by
  change ((true = true → MeasurableSet {p | ess (pullSeq Φ) p}) ∧
    ∀ μ : Measure (U N), IsProbabilityMeasure μ → μ.Regular →
      (∃ p : U ℕ, free p ∧ ∀ f : U N → ℝ, Continuous f →
        Tendsto (avgR (pullSeq Φ) (fun i => f (pure i))) p.toFilter (𝓝 (∫ y, f y ∂μ))) →
        μ {p | ess (pullSeq Φ) p} = 1) ↔ _
  constructor
  · rintro ⟨ms,full⟩
    have source : MeasurableSet {p | ess (pullSeq Φ) p} := ms rfl
    constructor
    · rw [← essPre]
      exact pack.symm.measurable source
    intro μ hμ
    obtain ⟨prob,reg⟩ := regIn hμ.1
    obtain ⟨p,hp,lim⟩ := (clusterJ Φ μ).mp hμ.2
    have prob' : IsProbabilityMeasure (μ.map pack.symm) :=
      ⟨by rw [Measure.map_apply pack.symm.measurable MeasurableSet.univ,
        Set.preimage_univ,measure_univ]⟩
    have reg' : (μ.map pack.symm).Regular := Measure.Regular.map pack.symm
    have key (f : U N → ℝ) (hf : Continuous f) :
        Tendsto (avgR (pullSeq Φ) (fun i => f (pure i))) p.toFilter
          (𝓝 (∫ y, f y ∂μ.map pack.symm)) := by
      rw [integral_map pack.symm.measurable.aemeasurable hf.aestronglyMeasurable]
      apply (lim (f ∘ pack.symm) (hf.comp pack.symm.continuous)).congr'
      exact Eventually.of_forall fun n => massJ Φ _ (hf.comp pack.symm.continuous) n
    have result : μ.map pack.symm {p | ess (pullSeq Φ) p} = 1 :=
      full (μ.map pack.symm) prob' reg' ⟨p,hp,key⟩
    rw [Measure.map_apply pack.symm.measurable source,essPre] at result
    exact result
  · rintro ⟨ms,full⟩
    constructor
    · intro _
      rw [essJ]
      exact pack.measurable ms
    rintro μ hp reg ⟨p,hfree,lim⟩
    have prob : IsProbabilityMeasure (μ.map pack) :=
      ⟨by rw [Measure.map_apply pack.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    have reg' : (μ.map pack).Regular := Measure.Regular.map pack
    have key : hasLimit Φ (μ.map pack) := by
      refine ⟨p,hfree,fun f hf => ?_⟩
      rw [integral_map pack.measurable.aemeasurable hf.aestronglyMeasurable]
      apply (lim (f ∘ pack) (hf.comp pack.continuous)).congr'
      exact Eventually.of_forall fun n => (massJ Φ f hf n).symm
    have result := full (μ.map pack) ⟨regOut _,(clusterJ Φ _).mpr key⟩
    rw [Measure.map_apply pack.measurable ms,← essJ] at result
    exact result

theorem solution : Audit.A3307.claim_33 ↔ Audit.A3307s33.claim_1 := by
  constructor
  · exact fun h Φ hΦ => (measureJ Φ).mp (h _ ((folJ Φ).mpr hΦ))
  · intro h F hf
    let Φ := fun i : PosNat => (F (predJ i) : Finset PosNat)
    have paired : pullSeq Φ = F := by funext n; rfl
    rw [← paired] at hf ⊢
    exact (measureJ Φ).mpr (h Φ ((folJ Φ).mp hf))

end Sub.S10793
