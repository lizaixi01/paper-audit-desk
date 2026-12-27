import Audit.A3307
import Audit.A3307s36
import Mathlib.Data.PNat.Equiv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10141

open Filter Audit.A3307 Audit.A3307s36 MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal Topology

def toN : ℕ+ ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
def trim (S : Set ℕ) : Set ℕ+ := toN ⁻¹' S
def place (A : Set ℕ+) : Set ℕ := toN '' A

theorem trimPlace (A : Set ℕ+) : trim (place A) = A :=
  Set.preimage_image_eq _ toN.injective

def powers {K : Type} [CommGroup K] (g : K) : Multiplicative ℕ →* K where
  toFun t := g ^ t.toAdd
  map_one' := pow_zero _
  map_mul' x y := pow_add g x.toAdd y.toAdd

theorem extendPowers {K : Type} [CommGroup K] (a : ℕ+ → K)
    (h : ∀ m n, a (m+n) = a m * a n) (m : ℕ+) :
    powers (a 1) (Multiplicative.ofAdd m.val) = a m := by
  change a 1 ^ m.val = a m
  obtain ⟨n,rfl⟩ := Equiv.pnatEquivNat.symm.surjective m
  change a 1 ^ (n+1) = a (Nat.succPNat n)
  induction n with
  | zero => rw [pow_one]; rfl
  | succ n ih =>
    have he : Nat.succPNat (n+1) = Nat.succPNat n + 1 := rfl
    rw [he,h,pow_succ,ih]

theorem trimBohr (B : Set ℕ) (hB : IsBohrSet B) :
    (∀ n ∈ B, 0 < n) ∧ bohr (trim B) false := by
  obtain ⟨K,g,t,ht,hc,hm,h2,m,bb,μ,a,U,⟨hμ,htr⟩,ho,hu,hb,rfl⟩ := hB
  let : AddCommGroup K := g
  let : TopologicalSpace K := t
  let : IsTopologicalAddGroup K := ht
  let : CompactSpace K := hc
  let : MetrizableSpace K := hm
  let : T2Space K := h2
  have he : m = borel K := @BorelSpace.measurable_eq K t m bb
  subst m
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MetricSpace K := metrizableSpaceMetric K
  let ν : Measure (Multiplicative K) := μ
  let : Measure.IsMulLeftInvariant ν := ⟨fun x => htr x.toAdd⟩
  have hν : ν univ = 1 := hμ
  have hmμ : Measure.IsHaarMeasure ν :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
      (by simp) (by rw [hν]; exact one_ne_zero) (by rw [hν]; exact ENNReal.one_ne_top)
  refine ⟨fun n hn => hn.1, Multiplicative K, inferInstance, inferInstance, inferInstance,
    inferInstance, fun n => Multiplicative.ofAdd (a n.val), U, ?_, ?_, ?_⟩
  · intro x y
    exact congrArg Multiplicative.ofAdd (map_add a x.val y.val)
  · exact ⟨ho,hu,by simp,ν,hmμ,hb⟩
  · ext n
    exact ⟨fun h => h.2,fun h => ⟨n.property,h⟩⟩

theorem placeBohr (A : Set ℕ+) (ha : bohr A false) : IsBohrSet (place A) := by
  obtain ⟨K,g,d,hc,ht,a,U,hm,hU,hs⟩ := ha
  let : CommGroup K := g
  let : MetricSpace K := d
  let : CompactSpace K := hc
  let : IsTopologicalGroup K := ht
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨ho,hu,_,μ,hμ,hb⟩ := hU
  let : μ.IsHaarMeasure := hμ
  let M := Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts K)
  have hM : M univ = 1 := Measure.haarMeasure_self
  have h0 : M (frontier U) = 0 := Measure.absolutelyContinuous_isHaarMeasure M μ hb
  let f : ℕ →+ Additive K :=
    { toFun := fun i => Additive.ofMul (a 1 ^ i)
      map_zero' := congrArg Additive.ofMul (pow_zero _)
      map_add' := fun i j => congrArg Additive.ofMul (pow_add _ i j) }
  refine ⟨Additive K, inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance, borel K, ⟨rfl⟩, M, f, U, ⟨hM,fun x => @Measure.IsMulLeftInvariant.map_mul_left_eq_self K _ _ M inferInstance x.toMul⟩,
    ho,hu,h0,?_⟩
  ext i
  have ef (n : ℕ+) : f n.val = Additive.ofMul (a n) :=
    congrArg Additive.ofMul (extendPowers a hm n)
  subst A
  constructor
  · rintro ⟨n,hn,rfl⟩
    refine ⟨n.property,?_⟩
    change f n.val ∈ _
    rw [ef]
    exact hn
  · rintro ⟨hi,h⟩
    let n : ℕ+ := ⟨i,hi⟩
    refine ⟨n,?_,rfl⟩
    change f n.val ∈ _ at h
    rw [ef] at h
    exact h

def sendW (F : W ℕ+) : W ℕ := fun i => (F i).map toN

theorem moveAdd (D : Finset ℕ+) (m : ℕ+) :
    (D.map toN).image (· + m.val) = (D.image (· + m)).map toN := by
  ext z
  simp only [Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨_,⟨n,hn,rfl⟩,rfl⟩
  · rintro ⟨_,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨_,⟨n,hn,rfl⟩,rfl⟩

def sigmaStable {X : Type} [DecidableEq X] (F : W X) (T : X → X) :=
  Tendsto (fun n =>
    ((((F n) \ ((F n).image T)) ∪ (((F n).image T) \ (F n))).card : ℝ) /
      ((F n).card : ℝ)) atTop (𝓝 0)

theorem stableEq {X : Type} [e : DecidableEq X] (F : W X) (T : X → X) :
    stableShifts F T ↔ sigmaStable F T := by
  have h : @sigmaStable X (Classical.typeDecidableEq X) F T ↔ @sigmaStable X e F T := by
    rw [Subsingleton.elim (Classical.typeDecidableEq X) e]
  exact h

def filled (G : W ℕ) (F : W ℕ+) := ∀ i : ℕ, 0 < i → G i = sendW F i

theorem sameShift (G : W ℕ) (F : W ℕ+) (hg : filled G F) (m : ℕ+) :
    stableShifts F (· + m) ↔
    Tendsto (fun i =>
      ((symmDiffFinset (translateFinset (G i) m.val) (G i)).card : ℝ) /
        ((G i).card : ℝ)) atTop (𝓝 0) := by
  rw [stableEq]
  unfold sigmaStable
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [hg i hi]
  simp only [sendW, symmDiffFinset, translateFinset, moveAdd, ← Finset.map_sdiff,
    ← Finset.map_union, Finset.card_map]
  rw [Finset.union_comm]

theorem sendFol (F : W ℕ+) (hF : fol F) : IsFolnerSequence (sendW F) := by
  refine ⟨fun i _ => Finset.map_nonempty.mpr (hF.1 i),?_,?_⟩
  · intro i n _ hn
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hn
    exact z.property
  · intro m hm
    exact (sameShift _ F (fun _ _ => rfl) ⟨m,hm⟩).mp (hF.2 _)

theorem fillFol (G : W ℕ) (hG : IsFolnerSequence G) :
    ∃ F : W ℕ+, fol F ∧ filled G F := by
  let F : W ℕ+ := fun i => if i = 0 then {1}
    else (G i).preimage toN toN.injective.injOn
  have hg : filled G F := by
    intro i hi
    ext n
    simp only [sendW,F,ite_eq_right hi.ne',Finset.mem_map,Finset.mem_preimage]
    constructor
    · intro hn
      exact ⟨⟨n,hG.2.1 i n hi hn⟩,hn,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  refine ⟨F,⟨?_,fun m => (sameShift _ _ hg m).mpr (hG.2.2 _ m.property)⟩,hg⟩
  intro i
  by_cases hi : i = 0
  · simp [F,hi]
  · have ht := hG.1 i (Nat.pos_of_ne_zero hi)
    rw [hg i (Nat.pos_of_ne_zero hi)] at ht
    exact Finset.map_nonempty.mp ht

theorem sameDensity (G : W ℕ) (F : W ℕ+) (hg : filled G F) (B : Set ℕ) :
    (∃ d, hasD F (trim B) d ∧ 0 < d) ↔ HasPositiveDensity G B := by
  have he : dens F (trim B) =ᶠ[atTop] densityTerm G B := by
    filter_upwards [eventually_gt_atTop 0] with i hi
    have hB : B ∩ (sendW F i : Set ℕ) =
        (((F i).filter (· ∈ trim B)).map toN : Finset ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, Finset.mem_coe,sendW,Finset.mem_map,Finset.mem_filter]
      constructor
      · rintro ⟨hn,y,hy,rfl⟩
        exact ⟨y,⟨hy,hn⟩,rfl⟩
      · rintro ⟨y,⟨hy,hn⟩,rfl⟩
        exact ⟨hn,y,hy,rfl⟩
    unfold densityTerm dens
    rw [hg i hi,hB,Set.ncard_coe_finset,Finset.card_map]
    simp only [sendW,Finset.card_map]
  exact ⟨fun ⟨d,h,h0⟩ => ⟨d,h0,Tendsto.congr' he h⟩,
         fun ⟨d,h0,h⟩ => ⟨d,Tendsto.congr' he.symm h,h0⟩⟩

noncomputable def harmonic36 {J : ℕ} (c : Fin J → ℂ) (θ : Fin J → ℝ) (n : ℕ) : ℂ :=
  ∑ j, c j * Complex.exp ((((2 : ℝ) * Real.pi * θ j * (n : ℝ)) : ℂ) * Complex.I)

theorem harmonicPos {J : ℕ} (c : Fin J → ℂ) (θ : Fin J → ℝ) (n : ℕ+) :
    harmonic36 c θ (toN n) = ∑ j, c j * chi (θ j) n := by
  apply Finset.sum_congr rfl
  intro j _
  unfold chi
  congr 2
  change (((2 : ℝ) * Real.pi * θ j * (n.val : ℝ)) : ℂ) * Complex.I = _
  push_cast
  ring

theorem indicatorPos (B : Set ℕ) (n : ℕ+) :
    indicatorSet B (toN n) = ind (trim B) n := by
  by_cases h : toN n ∈ B
  · exact (Set.indicator_of_mem h _).trans (ite_eq_left (show n ∈ trim B from h)).symm
  · exact (Set.indicator_of_notMem h _).trans (ite_eq_right (show n ∉ trim B from h)).symm

theorem avgSame (G : W ℕ) (F : W ℕ+) (hg : filled G F) (f : ℕ → ℂ) (g : ℕ+ → ℂ)
    (hfg : ∀ n, f (toN n) = g n) :
    energy F g =ᶠ[atTop] averageSquare G f := by
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp only [energy, avgR, averageSquare,hg i hi,sendW,Finset.card_map,Finset.sum_map,hfg]

theorem besLtSame (G : W ℕ) (F : W ℕ+) (hg : filled G F) (f : ℕ → ℂ) (g : ℕ+ → ℂ)
    (hfg : ∀ n, f (toN n) = g n) (ε : ℝ) (hp : 0 < ε) :
    sn F g < ENNReal.ofReal ε ↔ BesNormLt G f ε := by
  have hav := avgSame G F hg f g hfg
  have pos (i : ℕ) : 0 ≤ energy F g i :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  constructor
  · intro h
    have htop : sn F g ≠ ⊤ := (lt_of_lt_of_le h le_top).ne
    obtain ⟨c,hc,hce⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt htop).mp h)
    have hc0 := lt_of_le_of_lt ENNReal.toReal_nonneg hc
    have hu : sn F g < ENNReal.ofReal c := (ENNReal.lt_ofReal_iff_toReal_lt htop).mpr hc
    refine ⟨hp,c^2,by nlinarith,?_⟩
    unfold sn at hu
    filter_upwards [hav, eventually_lt_of_limsup_lt hu] with i hi hlt
    rw [← hi]
    exact ((Real.sqrt_lt (pos i) hc0.le).mp
      ((ENNReal.ofReal_lt_ofReal_iff hc0).mp hlt)).le
  · rintro ⟨_,b,hb,ht⟩
    obtain ⟨i,hi,hi'⟩ := (hav.and ht).exists
    have h0 : 0 ≤ b := (pos i).trans (hi.symm ▸ hi' : energy F g i ≤ b)
    refine lt_of_le_of_lt ?_
      ((ENNReal.ofReal_lt_ofReal_iff hp).mpr ((Real.sqrt_lt h0 hp.le).mpr hb))
    unfold sn
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hav,ht] with j he hj
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (he.le.trans hj))

theorem besSame (G : W ℕ) (F : W ℕ+) (hg : filled G F) (B : Set ℕ) :
    ind (trim B) ∈ bes F ↔ BesicovitchAlmostPeriodic G (indicatorSet B) := by
  constructor
  · intro h ε hε
    obtain ⟨v,⟨J,c,θ,hθ,ht⟩,hl⟩ := h ε hε
    refine ⟨harmonic36 c θ,⟨J,c,θ,hθ,fun _ => rfl⟩,?_⟩
    refine (besLtSame G F hg _ _ ?_ ε hε).mp hl
    intro n
    simp only [Pi.sub_apply,indicatorPos,harmonicPos,ht]
  · intro h ε hε
    obtain ⟨v,⟨J,c,θ,hθ,ht⟩,hl⟩ := h ε hε
    refine ⟨fun n => v (toN n),⟨J,c,θ,hθ,?_⟩,?_⟩
    · intro n
      exact (ht _).trans (harmonicPos c θ n)
    · refine (besLtSame G F hg (fun i => indicatorSet B i - v i) _ ?_ ε hε).mpr hl
      intro n
      simp only [Pi.sub_apply,indicatorPos]

theorem solution : Audit.A3307.claim_36 ↔ Audit.A3307s36.claim_1 := by
  constructor
  · intro hp B hB hne G hG
    obtain ⟨hb,hbohr⟩ := trimBohr B hB
    obtain ⟨n,hn⟩ := hne
    obtain ⟨F,hF,hg⟩ := fillFol G hG
    obtain ⟨ha,hd⟩ := hp (trim B) ⟨⟨n,hb n hn⟩,hn⟩ hbohr F hF
    exact ⟨(besSame G F hg B).mp ha,(sameDensity G F hg B).mp hd⟩
  · intro hn A hne ha F hF
    obtain ⟨hbes,hd⟩ := hn (place A) (placeBohr A ha) (hne.image toN) (sendW F) (sendFol F hF)
    have hg : filled (sendW F) F := fun _ _ => rfl
    have p := (besSame (sendW F) F hg (place A)).mpr hbes
    have q := (sameDensity (sendW F) F hg (place A)).mpr hd
    rw [trimPlace] at p q
    exact ⟨p,q⟩

end Sub.S10141
