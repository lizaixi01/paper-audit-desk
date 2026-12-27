import Audit.A3766
import Audit.A3766s22
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10088

open MeasureTheory ProbabilityTheory Audit.A3766 Audit.A3766s22
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X : Fin n → Ω → ℝ} {p : ℝ}

noncomputable def observed (ω : Ω) (X : Fin n → Ω → ℝ) : Fin n → Bool :=
  fun i => decide (X i ω = 1)

theorem boolMass (m : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hp : ∀ i, P.real {ω | X i ω = 1} = p) (w : Fin n → Bool) :
    P.real {ω | observed ω X = w} = bernoulliMass p n w := by
  let sets : Fin n → Set ℝ := fun i => if w i then {1} else {1}ᶜ
  have ms : ∀ i, MeasurableSet (sets i) := by
    intro i
    unfold sets
    split
    · exact measurableSet_singleton _
    · exact (measurableSet_singleton _).compl
  have ident : {ω | observed ω X = w} = ⋂ i ∈ Finset.univ, X i ⁻¹' sets i := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.mem_univ,forall_true_left,funext_iff]
    apply forall_congr'
    intro i
    cases he : w i <;> simp [observed,sets,he]
  have ha := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi Finset.univ
    (sets := sets) (fun i _ => ms i)
  have prob : ∀ i, P.real (X i ⁻¹' sets i) = if w i then p else 1-p := by
    intro i
    cases h : w i
    · have h1 : MeasurableSet (X i ⁻¹' {1}) := (m i) (measurableSet_singleton _)
      simp only [sets,h,Bool.false_eq_true,ite_false,Set.preimage_compl,
        measureReal_compl h1,probReal_univ]
      exact congrArg (fun s : ℝ => 1-s) (hp i)
    · simp only [sets,h,ite_true]
      exact hp i
  rw [ident,Measure.real,ha,ENNReal.toReal_prod]
  change ∏ i, P.real (X i ⁻¹' sets i) = _
  simp only [prob,Finset.prod_ite,Finset.prod_const,bernoulliMass,succCount]
  have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i => w i = true)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  congr 2
  omega

theorem lawTransfer (m : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hp : ∀ i, P.real {ω | X i ω = 1} = p) (g : ℝ → Prop) :
    P.real {ω | g ((∑ i, X i ω)/(n:ℝ))} =
      ∑ w : Fin n → Bool, if g ((succCount n w:ℝ)/(n:ℝ)) then bernoulliMass p n w else 0 := by
  let F : (Fin n → Bool) → Set Ω := fun w =>
    if g ((succCount n w:ℝ)/(n:ℝ)) then {ω | observed ω X = w} else ∅
  have pair : Pairwise (fun u v => Disjoint (F u) (F v)) := by
    intro u v huv
    simp only [F]
    split <;> split
    · exact Set.disjoint_left.mpr fun ω hu hv => huv (Eq.trans (Eq.symm hu) hv)
    all_goals simp
  have ms : ∀ w, MeasurableSet (F w) := by
    intro w
    unfold F
    split
    · have e : {ω | observed ω X = w} = ⋂ i, {ω | observed ω X i = w i} := by
        ext ω
        simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff]
      rw [e]
      apply MeasurableSet.iInter
      intro i
      cases he : w i
      · simp only [observed,decide_eq_false_iff_not]
        exact ((m i) (measurableSet_singleton (1:ℝ))).compl
      · simp only [observed,decide_eq_true_eq]
        exact (m i) (measurableSet_singleton (1:ℝ))
    · exact MeasurableSet.empty
  have ae : {ω | g ((∑ i, X i ω)/(n:ℝ))} =ᵐ[P] ⋃ w, F w := by
    filter_upwards [ae_all_iff.mpr h01] with ω hω
    have cnt : (∑ i, X i ω) = (succCount n (observed ω X) : ℝ) := by
      rw [succCount,← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hω i with he|he <;> simp [observed,he]
    change g ((∑ i, X i ω)/(n:ℝ)) ↔ ω ∈ ⋃ w, F w
    rw [cnt,Set.mem_iUnion]
    constructor
    · intro a
      exact ⟨observed ω X,by simp [F,a]⟩
    · rintro ⟨w,hw⟩
      simp only [F] at hw
      split at hw
      next a => rw [show observed ω X = w from hw]; exact a
      next => exact (Set.notMem_empty _ hw).elim
  rw [measureReal_congr ae,measureReal_iUnion_fintype pair ms]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [F]
  split
  · exact boolMass m hi hp w
  · exact measureReal_empty

theorem experiment (n : ℕ) (l : 0 ≤ p) (r : p ≤ 1) :
    ∃ (Q : Measure (Fin n → Bool)) (Y : Fin n → (Fin n → Bool) → ℝ),
      IsProbabilityMeasure Q ∧ (∀ i, Measurable (Y i)) ∧ iIndepFun Y Q ∧
      (∀ i j, IdentDistrib (Y i) (Y j) Q Q) ∧
      (∀ i, ∀ᵐ ω ∂Q, Y i ω = 0 ∨ Y i ω = 1) ∧
      (∀ i, Q.real {ω | Y i ω = 1} = p) := by
  let t : unitInterval := ⟨p,l,r⟩
  let μ : Fin n → Measure Bool := fun _ => bernoulliMeasure true false t
  let Q := Measure.pi μ
  let f : Bool → ℝ := fun b => if b then 1 else 0
  let Y : Fin n → (Fin n → Bool) → ℝ := fun i ω => f (ω i)
  have mf : Measurable f := measurable_of_finite _
  have my : ∀ i, Measurable (Y i) := fun i => mf.comp (measurable_pi_apply i)
  have mm (i : Fin n) : Q.map (Y i) = (μ i).map f := by
    change Q.map (f ∘ Function.eval i) = _
    rw [← Measure.map_map mf (measurable_pi_apply i), (measurePreserving_eval μ i).map_eq]
  refine ⟨Q,Y,by dsimp [Q,μ]; infer_instance,my,?_,?_,?_,?_⟩
  · exact iIndepFun_pi (μ := μ) (X := fun _ => f) fun _ => mf.aemeasurable
  · exact fun i j => ⟨(my i).aemeasurable,(my j).aemeasurable,(mm i).trans (mm j).symm⟩
  · intro i
    exact Filter.Eventually.of_forall fun ω => by cases e : ω i <;> simp [Y,f,e]
  · intro i
    have e : {ω | Y i ω = 1} = (Function.eval i : (Fin n → Bool) → Bool) ⁻¹' ({true} : Set Bool) := by
      ext ω
      change (f (ω i) = 1) ↔ ω i = true
      cases ω i <;> simp [f]
    rw [e,Measure.real,(measurePreserving_eval μ i).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem t
      (measurableSet_singleton true) rfl (by decide : false ∉ ({true} : Set Bool))

theorem solution : Audit.A3766.claim_22 ↔ Audit.A3766s22.claim_1 := by
  constructor
  · intro h n npos p φ l r pos b
    obtain ⟨Q,Y,hQ,m,ind,iid,supp,mass⟩ := experiment n l r
    letI := hQ
    have q := h _ Q n Y p φ npos l r pos b m ind iid supp mass
    have upper := lawTransfer m ind supp mass (fun z => (1+φ)*p ≤ z)
    have lower := lawTransfer m ind supp mass (fun z => z ≤ (1-φ)*p)
    rw [neg_div,neg_div] at q
    refine ⟨?_,?_⟩
    · refine le_trans ?_ q.1
      rw [upper]
      apply le_of_eq
      unfold bernoulliSumProbUp
      apply Finset.sum_congr rfl
      intro i _
      congr 1
    · refine le_trans ?_ q.2
      rw [lower]
      apply le_of_eq
      unfold bernoulliSumProbDown
      apply Finset.sum_congr rfl
      intro i _
      congr 1
  · intro h Ω _ P _ n X p φ npos l r pos b m ind _ supp mass
    have q := h n npos p φ l r pos b
    have upper := lawTransfer m ind supp mass (fun z => (1+φ)*p ≤ z)
    have lower := lawTransfer m ind supp mass (fun z => z ≤ (1-φ)*p)
    rw [neg_div,neg_div]
    refine ⟨?_,?_⟩
    · refine le_trans ?_ q.1
      rw [upper]
      apply le_of_eq
      unfold bernoulliSumProbUp
      apply Finset.sum_congr rfl
      intro i _
      congr 1
    · refine le_trans ?_ q.2
      rw [lower]
      apply le_of_eq
      unfold bernoulliSumProbDown
      apply Finset.sum_congr rfl
      intro i _
      congr 1

end Sub.S10088
