import Audit.A3307
import Audit.A3307s48
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9990

open Audit.A3307 Audit.A3307s48 Filter MeasureTheory
open scoped Classical ENNReal

theorem windows {G : Type} [Group G] (F : W G) :
    folG F ↔ IsTwoSidedFolner F := by
  simp only [folG,IsTwoSidedFolner,smallMove,stableShifts,gapSet,Finset.union_comm]

theorem squareLimit {G : Type} (F : W G) (f : CF G) :
    sn F f ^ 2 = besSq F f := by
  have hmono : Monotone (fun x : ℝ≥0∞ => x ^ 2) :=
    fun _ _ h => pow_le_pow_left₀ (bot_le) h 2
  have hcont : Continuous (fun x : ℝ≥0∞ => x ^ 2) := ENNReal.continuous_pow 2
  have havg (i : ℕ) : 0 ≤ energy F f i := by
    unfold energy avgR
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  unfold sn
  rw [hmono.map_limsup_of_continuousAt _ hcont.continuousAt]
  simp only [Function.comp_def, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (havg _)]
  rfl

theorem finiteSame {G : Type} (F : W G) (f : CF G) :
    inL F f ↔ InL2 F f := by
  unfold InL2 inL
  simp [← squareLimit]

theorem ltSame {G : Type} (F : W G) (f : CF G) (ε : ℝ) :
    sn F f < ENNReal.ofReal ε ↔ besNormLt F f ε := by
  unfold besNormLt
  rw [← squareLimit, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]
  simp only [ENNReal.pow_lt_top_iff, OfNat.ofNat_ne_zero, or_false]
  constructor
  · intro h
    have ht := lt_of_lt_of_le h le_top
    exact ⟨ht,(ENNReal.lt_ofReal_iff_toReal_lt ht.ne).mp h⟩
  · rintro ⟨ht,h⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt ht.ne).mpr h

theorem compactSame {G : Type} [Group G] (F : W G) (f : CF G) :
    gCmp F f ↔ IsCompactAlong F f := by
  constructor
  · rintro ⟨hL,h⟩
    refine ⟨(finiteSame F f).mp hL,?_⟩
    intro ε he
    obtain ⟨E,hE⟩ := h ε he
    obtain ⟨a,ha,_⟩ := hE 1
    refine ⟨E,⟨a,ha⟩,?_⟩
    intro g
    obtain ⟨b,hb,hs⟩ := hE g
    exact ⟨b,hb,(ltSame F _ ε).mp hs⟩
  · rintro ⟨hL,h⟩
    refine ⟨(finiteSame F f).mpr hL,?_⟩
    intro ε he
    obtain ⟨E,_,hE⟩ := h ε he
    refine ⟨E,?_⟩
    intro g
    obtain ⟨b,hb,hs⟩ := hE g
    exact ⟨b,hb,(ltSame F _ ε).mpr hs⟩

theorem bohrSame {G : Type} [Group G] (B : Set G) :
    gBohr B true ↔ IsBohr0Set B := by
  constructor
  · rintro ⟨K,g,t,sep,cp,ct,a,U,⟨ho,hn,h1,μ,hm,hz⟩,hb⟩
    let : MeasurableSpace K := @borel K t
    exact ⟨@Bohr0Data.mk G _ B K g t cp sep ct (borel K) ⟨rfl⟩ μ hm a U hn ho (h1 rfl) hz hb⟩
  · rintro ⟨@⟨K,g,t,cp,sep,ct,ms,bs,μ,hm,a,U,hn,ho,h1,hz,hb⟩⟩
    have he : ms = @borel K t := @BorelSpace.measurable_eq K t ms bs
    subst ms
    exact ⟨K,g,t,sep,cp,ct,a,U,⟨ho,hn,fun _ => h1,μ,hm,hz⟩,hb⟩

theorem solution : Audit.A3307.claim_48 ↔ Audit.A3307s48.claim_1 := by
  constructor
  · intro h G g cnt F hw f _ hc ε he
    obtain ⟨B,hB,hs⟩ := h G F ((windows F).mpr hw) f ((compactSame F f).mpr hc) ε he
    exact ⟨B,(bohrSame B).mp hB,fun {b} hb => (ltSame F _ ε).mp (hs b hb)⟩
  · intro h G g cnt F hw f hc ε he
    have hf := (compactSame F f).mp hc
    obtain ⟨B,hB,hs⟩ := h G F ((windows F).mp hw) f hf.1 hf ε he
    exact ⟨B,(bohrSame B).mpr hB,fun b hb => (ltSame F _ ε).mpr (hs hb)⟩

end Sub.S9990
