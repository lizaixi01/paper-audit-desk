import Audit.A3635
import Audit.A3635s4
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10791

open MeasureTheory Audit.A3635s4 Finset
open scoped ENNReal
universe u

private theorem convertLaw {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (c : Fin m → ℝ) (X : Fin m → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hi : jointIndependentBits μ X) (p : Fin m → ℝ)
    (hp : ∀ i, μ.real {ω | X i ω = 1} = p i) (t : ℝ) :
    weightedExpectation μ c X = ∑ i, c i * p i ∧
    μ.real {ω | |weightedSum c X ω - weightedExpectation μ c X| ≥ t} =
      ∑ S ∈ (univ : Finset (Fin m)).powerset.filter
          (fun S => t ≤ |(∑ i ∈ S, c i) - ∑ i, c i*p i|),
        ∏ i, if i ∈ S then p i else 1-p i := by
  classical
  have me (i : Fin m) : MeasurableSet {ω | X i ω = 1} :=
    measurableSet_eq_fun (hm i) measurable_const
  have form (i) : X i = ({ω | X i ω = 1} : Set Ω).indicator 1 := by
    ext ω
    rcases hb i ω with e|e <;> simp [e,Set.indicator]
  have ig (i) : Integrable (X i) μ := by
    rw [form i]
    exact (integrable_const (1 : ℝ)).indicator (me i)
  have he : weightedExpectation μ c X = ∑ i, c i*p i := by
    unfold weightedExpectation weightedSum
    rw [integral_finsetSum _ (fun i _ => (ig i).const_mul (c i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul,form i,integral_indicator_one (me i),hp i]
  refine ⟨he,?_⟩
  let hits (ω : Ω) := univ.filter fun i => X i ω = 1
  let E (S : Finset (Fin m)) := {ω | hits ω = S}
  let b (S : Finset (Fin m)) (i : Fin m) := decide (i ∈ S)
  have ev (S : Finset (Fin m)) :
      E S = {ω | ∀ i, X i ω = bitValue (b S i)} := by
    ext ω
    change hits ω = S ↔ _
    simp only [Set.mem_ofPred_eq,Finset.ext_iff,hits,mem_filter,mem_univ,true_and]
    apply forall_congr'
    intro i
    by_cases h : i ∈ S
    · simp [b,bitValue,h]
    · rcases hb i ω with e|e <;> simp [b,bitValue,h,e]
  have mes (S) : MeasurableSet (E S) := by
    rw [ev,Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (hm i) measurable_const)
  have prob (S) : μ.real (E S) = ∏ i, if i ∈ S then p i else 1-p i := by
    rw [ev,Measure.real,hi (b S)]
    refine prod_congr rfl (fun i _ => ?_)
    by_cases h : i ∈ S
    · simpa [h,b,bitValue,Measure.real] using hp i
    have comp : {ω | X i ω = 0} = {ω | X i ω = 1}ᶜ := by
      ext ω
      rcases hb i ω with e|e <;> simp [e]
    have z : μ.real {ω | X i ω = 0} = 1-p i := by
      rw [comp,measureReal_compl (me i),hp i]
      simp [Measure.real]
    simpa [h,b,bitValue,Measure.real] using z
  have eqs (ω : Ω) : weightedSum c X ω = ∑ i ∈ hits ω, c i := by
    unfold weightedSum hits
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    rcases hb i ω with e|e <;> simp [e]
  let T := (univ : Finset (Fin m)).powerset.filter
      (fun S => t ≤ |(∑ i ∈ S, c i) - ∑ i, c i*p i|)
  have et : {ω | |weightedSum c X ω - weightedExpectation μ c X| ≥ t} =
      ⋃ S ∈ T, E S := by
    ext ω
    simp only [Set.mem_ofPred_eq,eqs,he,Set.mem_iUnion,E]
    constructor
    · intro hd
      exact ⟨hits ω,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hd⟩,rfl⟩
    · rintro ⟨S,hs,eq⟩
      rw [eq]
      exact (mem_filter.mp hs).2
  have disj : (T:Set (Finset (Fin m))).PairwiseDisjoint E := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro S _ U _ ⟨ω,hs,hu⟩
    exact (show hits ω = S from hs).symm.trans hu
  rw [et,measureReal_biUnion_finset disj (fun s _ => mes s)]
  exact sum_congr rfl (fun i _ => prob i)

private theorem toMeasure (h : Audit.A3635.claim_4) : Audit.A3635s4.claim_1.{u} := by
  intro Ω inst μ prob m hm c hc X hx hb hi t ht
  let p := fun i => μ.real {ω | X i ω = 1}
  have ht' := ht.eq_or_lt
  rcases ht' with e|hpos
  · subst t
    have q : (μ {ω | |weightedSum c X ω - weightedExpectation μ c X| ≥ 0}).toReal ≤ 1 :=
      measureReal_le_one
    simp only [neg_zero,zero_pow (by decide : 2 ≠ 0),zero_div,Real.exp_zero,mul_one]
    linarith
  obtain ⟨he,hmass⟩ := convertLaw μ c X hx hb hi p (fun _ => rfl) t
  have mx : ∃ i, c i = coeffMax hm c := by
    obtain ⟨i,_,q⟩ := Finset.exists_mem_eq_sup'
      (s:=univ) ⟨⟨0,hm⟩,mem_univ _⟩ c
    exact ⟨i,q.symm⟩
  have bounds (i : Fin m) : 0 < c i ∧ c i ≤ coeffMax hm c ∧ 0 ≤ p i ∧ p i ≤ 1 :=
    ⟨hc i, Finset.le_sup' c (mem_univ i), measureReal_nonneg,measureReal_le_one⟩
  change μ.real _ ≤ _
  rw [hmass,he]
  exact h m c p _ t bounds mx hpos

private theorem toFinite (h : Audit.A3635s4.claim_1.{u}) : Audit.A3635.claim_4 := by
  intro m c p C t bd mx ht
  have hm : 0 < m := by
    obtain ⟨i,_⟩ := mx
    exact Nat.zero_lt_of_lt i.isLt
  let Ω := ULift.{u} Bool
  let _ : MeasurableSpace Ω := ⊤
  have allm (s : Set Ω) : MeasurableSet s := by trivial
  let v : Ω → ℝ := fun z => bitValue z.down
  let dist : Fin m → Measure Ω := fun i =>
    ENNReal.ofReal (p i) • Measure.dirac (ULift.up true) +
    ENNReal.ofReal (1-p i) • Measure.dirac (ULift.up false)
  have pd : ∀ i, IsProbabilityMeasure (dist i) := by
    intro i
    constructor
    simp only [dist,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (bd i).2.2.1 (sub_nonneg.mpr (bd i).2.2.2)]
    simp
  let μ := Measure.pi dist
  let X : Fin m → (Fin m → Ω) → ℝ := fun i ω => v (ω i)
  have hmX : ∀ i, Measurable (X i) := fun i =>
    (show Measurable v from fun _ _ => allm _).comp (measurable_pi_apply i)
  have binary : ∀ i ω, X i ω = 0 ∨ X i ω = 1 := by
    intro i ω
    unfold X v bitValue
    split <;> simp
  have eval_mass (i : Fin m) (r : ℝ) :
      μ {ω | X i ω = r} = dist i {z | v z = r} :=
    (measurePreserving_eval dist i).measure_preimage (allm {z | v z = r}).nullMeasurableSet
  have hprob (i) : μ.real {ω | X i ω = 1} = p i := by
    rw [Measure.real,eval_mass]
    have one : (ULift.up true : Ω) ∈ {z : Ω | z.down = true} := rfl
    have zero : (ULift.up false : Ω) ∉ {z : Ω | z.down = true} := by
      change ¬ false = true
      decide
    simp [dist,v,bitValue,Set.indicator]
    rw [if_pos one,if_neg zero,add_zero,ENNReal.toReal_ofReal (bd i).2.2.1]
  have hind : jointIndependentBits μ X := by
    intro b
    let S : Fin m → Set Ω := fun i => {z | v z = bitValue (b i)}
    have boxes : {ω | ∀ i, X i ω = bitValue (b i)} = Set.univ.pi S := by
      ext ω
      simp only [Set.mem_univ_pi,S,X,Set.mem_ofPred_eq]
    rw [boxes,Measure.pi_pi,ENNReal.toReal_prod]
    refine prod_congr rfl (fun i _ => ?_)
    rw [eval_mass]
  have hc : coeffMax hm c = C := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => (bd i).2.1
    · obtain ⟨i,e⟩ := mx
      rw [← e]
      exact le_sup' c (mem_univ i)
  obtain ⟨he,hevent⟩ := convertLaw μ c X hmX binary hind p hprob t
  have r := h μ inferInstance m hm c (fun i => (bd i).1) X hmX binary hind t ht.le
  change μ.real _ ≤ _ at r
  rw [hevent,he,hc] at r
  exact r

theorem solution : Audit.A3635.claim_4 ↔ Audit.A3635s4.claim_1.{u} :=
  ⟨toMeasure,toFinite⟩

end Sub.S10791
