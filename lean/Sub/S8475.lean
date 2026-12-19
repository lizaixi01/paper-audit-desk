import Mathlib
import Audit.A7286

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8475

open Audit.A7286 Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

-- arXiv 1102.2853v2, Theorem 1.4. Independent layers of resamplings
-- encode a witness. Prepending one operation gives a pointwise
-- inequality for the mass of all witnesses of bounded depth.
variable (D : MTSetup)

local instance probμ : IsProbabilityMeasure D.prob := by
  unfold MTSetup.prob; infer_instance
local instance probR : IsProbabilityMeasure D.randMeasure := by
  unfold MTSetup.randMeasure; infer_instance

abbrev Pay := {f : D.Ω → ℝ≥0∞ // Measurable f}
abbrev Operator := Function.End (Pay D)

noncomputable def price (A : D.E) := D.prob (D.event A)
noncomputable def redraw (A : D.E) (p : D.Ω × D.Ω) := D.resample p.1 p.2 A

lemma measurableDraw (A : D.E) : Measurable (redraw D A) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ D.vbl A
  · simp only [redraw,MTSetup.resample,Function.updateFinset,hi,dite_eq_left]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [redraw,MTSetup.resample,Function.updateFinset,hi]
    exact (measurable_pi_apply _).comp measurable_fst

noncomputable def gate (A : D.E) : Operator D := fun f =>
  ⟨(D.event A).indicator (fun x => ∫⁻ y, f.val (D.resample x y A) ∂D.prob),
    ((f.property.comp (measurableDraw D A)).lintegral_prod_right').indicator (D.measEvent A)⟩

noncomputable def unitPay : Pay D := ⟨fun _ => 1,measurable_const⟩

lemma gateOn (A : D.E) (f : Pay D) (x : D.Ω) (h : x ∈ D.event A) :
    (gate D A f).val x = ∫⁻ y, f.val (D.resample x y A) ∂D.prob :=
  by simp [gate,h]

lemma gateOff (A : D.E) (f : Pay D) (x : D.Ω) (h : x ∉ D.event A) :
    (gate D A f).val x = 0 := by simp [gate,h]

lemma gateOne (A : D.E) (x : D.Ω) :
    (gate D A (unitPay D)).val x = if x ∈ D.event A then 1 else 0 := by
  split
  · rename_i h
    rw [gateOn _ _ _ _ h]
    simp [unitPay]
  · exact gateOff _ _ _ _ (by assumption)

lemma gateMono (A : D.E) : Monotone (gate D A) := by
  intro f g h
  change ∀ x, (gate D A f).val x ≤ (gate D A g).val x
  intro x
  by_cases hx : x ∈ D.event A
  · rw [gateOn _ _ _ _ hx,gateOn _ _ _ _ hx]
    exact lintegral_mono fun _ => h _
  · rw [gateOff _ _ _ _ hx,gateOff _ _ _ _ hx]

lemma noChange {A B : D.E} (h : ¬ D.adj A B) (x y : D.Ω) :
    D.resample x y A ∈ D.event B ↔ x ∈ D.event B := by
  apply D.depends
  intro i hi
  have out : i ∉ D.vbl A := fun m => h ⟨i,m,hi⟩
  simp [MTSetup.resample, Function.updateFinset,out]

lemma flipAdj {A B : D.E} (h : D.adj A B) : D.adj B A :=
  let ⟨i,h₁,h₂⟩ := h; ⟨i,h₂,h₁⟩

lemma gateComm {A B : D.E} (h : ¬ D.adj A B) : Commute (gate D A) (gate D B) := by
  have k : ¬D.adj B A := fun p => h (flipAdj D p)
  have eq (x y z : D.Ω) : D.resample (D.resample x y A) z B =
      D.resample (D.resample x z B) y A := by
    funext i
    by_cases ha : i ∈ D.vbl A
    · have hb : i ∉ D.vbl B := fun m => h ⟨i,ha,m⟩
      simp [MTSetup.resample,Function.updateFinset,ha,hb]
    · simp [MTSetup.resample,Function.updateFinset,ha]
  change gate D A * gate D B = gate D B * gate D A
  funext f
  apply Subtype.ext
  funext x
  change (gate D A (gate D B f)).val x = (gate D B (gate D A f)).val x
  by_cases ha : x ∈ D.event A
  · rw [gateOn _ _ _ _ ha]
    by_cases hb : x ∈ D.event B
    · rw [gateOn _ _ _ _ hb]
      simp_rw [fun y => gateOn D B f (D.resample x y A) ((noChange D h x y).mpr hb),
        fun z => gateOn D A f (D.resample x z B) ((noChange D k x z).mpr ha)]
      have hm : Measurable (fun p : D.Ω × D.Ω =>
          f.val (D.resample (D.resample x p.1 A) p.2 B)) :=
        f.property.comp ((measurableDraw D B).comp
          (((measurableDraw D A).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
      rw [lintegral_lintegral_swap hm.aemeasurable]
      simp_rw [eq]
    · rw [gateOff _ _ _ _ hb]
      simp_rw [fun y => gateOff D B f (D.resample x y A) (mt (noChange D h x y).mp hb)]
      simp
  · rw [gateOff _ _ _ _ ha]
    by_cases hb : x ∈ D.event B
    · rw [gateOn _ _ _ _ hb]
      simp_rw [fun z => gateOff D A f (D.resample x z B) (mt (noChange D k x z).mp ha)]
      simp
    · rw [gateOff _ _ _ _ hb]

noncomputable def mass (f : Pay D) := ∫⁻ x, f.val x ∂D.prob

lemma unitMass : mass D (unitPay D) = 1 := by simp [mass,unitPay]

-- Split the product law along the variable set of A. The indicator
-- uses the old first factor, whereas the continuation uses the fresh
-- first factor and the old second factor.

lemma productSwap {U V Ω : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Ω]
    (p : Measure Ω) (μ : Measure U) (ν : Measure V)
    [IsProbabilityMeasure p] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Ω ≃ᵐ U × V) (mp : MeasurePreserving E p (μ.prod ν))
    (A : Set Ω) (hA : MeasurableSet A)
    (red : Ω → Ω → Ω) (hm : Measurable (Function.uncurry red))
    (unchanged : ∀ u v w, E.symm (u,v) ∈ A ↔ E.symm (u,w) ∈ A)
    (draw : ∀ u v a b, red (E.symm (u,v)) (E.symm (a,b)) = E.symm (a,v))
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, A.indicator (fun t => ∫⁻ y, f (red t y) ∂p) x ∂p) =
      p A * ∫⁻ x, f x ∂p := by
  have splitLaw (g : Ω → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, g x ∂p) = ∫⁻ u, ∫⁻ v, g (E.symm (u,v)) ∂ν ∂μ := by
    rw [← (MeasurePreserving.symm E mp).lintegral_comp hg]
    exact lintegral_prod _ (hg.comp E.symm.measurable).aemeasurable
  have hi : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hA
  have mg : Measurable (A.indicator (fun x => ∫⁻ y, f (red x y) ∂p)) :=
    ((hf.comp hm).lintegral_prod_right').indicator hA
  have fresh (u : U) (v : V) :
      (∫⁻ y, f (red (E.symm (u,v)) y) ∂p) = ∫⁻ a, f (E.symm (a,v)) ∂μ := by
    have m : Measurable (fun y => f (red (E.symm (u,v)) y)) :=
      hf.comp (hm.comp (measurable_const.prodMk measurable_id))
    rw [splitLaw _ m]
    simp [draw]
  have mhi : Measurable (fun u => ∫⁻ v, A.indicator (1 : Ω → ℝ≥0∞) (E.symm (u,v)) ∂ν) :=
    (hi.comp E.symm.measurable).lintegral_prod_right'
  rw [splitLaw _ mg,← lintegral_indicator_one hA,splitLaw _ hi,← lintegral_mul_const _ mhi]
  apply lintegral_congr
  intro u
  obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure ν
  by_cases h : E.symm (u,w) ∈ A
  · have ev (v : V) := (unchanged u v w).mpr h
    simp only [Set.indicator_of_mem (ev _),Pi.one_apply,lintegral_const,measure_univ,
      mul_one,one_mul,fresh]
    rw [splitLaw _ hf]
    symm
    exact lintegral_lintegral_swap (hf.comp E.symm.measurable).aemeasurable
  · have out (v : V) := mt (unchanged u v w).mp h
    simp [Set.indicator_of_notMem (out _)]

lemma gateMass (A : D.E) (f : Pay D) :
    mass D (gate D A f) = price D A * mass D f := by
  let S := fun i => i ∈ D.vbl A
  let U := ∀ i : Subtype S, D.X i.val
  let V := ∀ i : {i // ¬ S i}, D.X i.val
  let E : D.Ω ≃ᵐ U × V := MeasurableEquiv.piEquivPiSubtypeProd D.X S
  have mp := measurePreserving_piEquivPiSubtypeProd (α := D.X) D.ν S
  have left (u : U) (v : V) (i : D.P) (h : S i) :
      E.symm (u,v) i = u ⟨i,h⟩ :=
    congrFun (congrArg Prod.fst (E.apply_symm_apply (u,v))) ⟨i,h⟩
  have right (u : U) (v : V) (i : D.P) (h : ¬S i) :
      E.symm (u,v) i = v ⟨i,h⟩ :=
    congrFun (congrArg Prod.snd (E.apply_symm_apply (u,v))) ⟨i,h⟩
  have unchanged (u : U) (v w : V) : E.symm (u,v) ∈ D.event A ↔ E.symm (u,w) ∈ D.event A :=
    D.depends A _ _ fun i h => (left u v i h).trans (left u w i h).symm
  have draw (u : U) (v : V) (u' : U) (v' : V) :
      D.resample (E.symm (u,v)) (E.symm (u',v')) A = E.symm (u',v) := by
    funext i
    by_cases h : i ∈ D.vbl A
    · simp only [MTSetup.resample,Function.updateFinset,h,dite_eq_left]
      exact (left u' v' i h).trans (left u' v i h).symm
    · simp only [MTSetup.resample,Function.updateFinset,h]
      exact (right u v i h).trans (right u' v i h).symm
  exact productSwap (Measure.pi D.ν) _ _ E mp (D.event A) (D.measEvent A)
    (fun x y => D.resample x y A) (measurableDraw D A) unchanged draw f.val f.property

abbrev Family := Finset D.E
abbrev Witness := List (Family D)
def touches (a b : D.E) := b = a ∨ D.adj a b
def apart (b : D.E) (S : Family D) := ∀ a ∈ S, ¬ touches D a b
def free (b : D.E) (h : Witness D) := ∀ S ∈ h, apart D b S
def ready (P S : Family D) :=
  (∀ b ∈ S, ∃ a ∈ P, touches D a b) ∧ IsIndependentSet D.adj S

noncomputable def children (P : Family D) := univ.filter (ready D P)
noncomputable def weight (g : D.E → ℝ≥0∞) (S : Family D) := ∏ i ∈ S, g i
noncomputable def budget (a : D.E) := ENNReal.ofReal (D.mu a)
noncomputable def sumI (P : Family D) := ∑ S ∈ children D P, weight D (budget D) S

lemma freeCons (b : D.E) (S : Family D) (l : Witness D) :
    free D b (S::l) ↔ apart D b S ∧ free D b l := List.forall_mem_cons

lemma childMem (S P : Family D) : S ∈ children D P ↔ ready D P S := by
  simp [children]

lemma emptyChild (P : Family D) : ∅ ∈ children D P := by
  rw [childMem]
  simp [ready,IsIndependentSet]

lemma apartOut {b : D.E} {S : Family D} (h : apart D b S) : b ∉ S :=
  fun m => h b m (Or.inl rfl)

lemma moreParent {P Q S : Family D} (h : S ∈ children D P) (le : P ⊆ Q) :
    S ∈ children D Q := by
  rw [childMem] at h ⊢
  exact ⟨fun i hi => by
    obtain ⟨a,ha,u⟩ := h.1 i hi
    exact ⟨a,le ha,u⟩,h.2⟩

lemma addChild {P S : Family D} {b : D.E} (h : S ∈ children D P)
    (a : apart D b S) (n : ¬apart D b P) : insert b S ∈ children D P := by
  rw [childMem] at h ⊢
  unfold apart at n
  push Not at n
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|m
    · exact n
    · exact h.1 _ m
  intro i hi j hj ne e
  rcases mem_insert.mp hi with rfl|mi
  · have z : j ∈ S := (mem_insert.mp hj).resolve_left ne.symm
    exact a _ z (Or.inr (flipAdj D e))
  rcases mem_insert.mp hj with rfl|mj
  · exact a _ mi (Or.inr e)
  exact h.2 _ mi _ mj ne e

lemma oneI (a : D.E) :
    sumI D {a} = ENNReal.ofReal (indepSum D.adj D.mu a) := by
  have e : children D {a} =
      (closedNeighborhood D.adj a).powerset.filter (IsIndependentSet D.adj) := by
    ext S
    rw [childMem,mem_filter,mem_powerset]
    simp [ready,closedNeighborhood,touches,Finset.subset_iff]
  rw [sumI,e,indepSum,ENNReal.ofReal_sum_of_nonneg (by
    intro S _
    split
    · exact prod_nonneg fun i _ => (D.muPos i).le
    · exact le_rfl),sum_filter]
  apply sum_congr rfl
  intro S _
  unfold weight budget
  split
  · exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => (D.muPos i).le)).symm
  · exact ENNReal.ofReal_zero.symm

lemma branchLe (P : Family D) : sumI D P ≤ ∏ a ∈ P, sumI D {a} := by
  induction P using Finset.induction_on with
  | empty =>
    have e : children D ∅ = {∅} := by
      ext S
      rw [childMem,mem_singleton]
      constructor
      · exact fun h => eq_empty_iff_forall_notMem.mpr
          (fun b hb => by obtain ⟨a,ha,_⟩ := h.1 b hb;exact notMem_empty _ ha)
      · rintro rfl;exact (childMem _ _ _).mp (emptyChild D ∅)
    simp [sumI,e,weight]
  | insert a P ha ih =>
    rw [prod_insert ha]
    apply le_trans _ (mul_le_mul_right ih (sumI D {a}))
    let K := closedNeighborhood D.adj a
    let cut (S : Family D) := (S ∩ K,S \ K)
    have e (S : Family D) : (cut S).1 ∪ (cut S).2 = S := by
      ext b
      simp only [cut,mem_union,mem_inter,mem_sdiff]
      tauto
    have inj : Function.Injective cut := by
      intro S T h
      exact (e S).symm.trans ((congrArg (fun u => u.1 ∪ u.2) h).trans (e T))
    have sub : (children D (insert a P)).image cut ⊆ children D {a} ×ˢ children D P := by
      intro t ht
      obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
      obtain ⟨h,ind⟩ := (childMem _ _ _).mp hS
      have subInd (T : Family D) (s : T ⊆ S) : IsIndependentSet D.adj T :=
        fun i hi j hj => ind _ (s hi) _ (s hj)
      rw [mem_product,childMem,childMem]
      refine ⟨⟨?_,subInd _ inter_subset_left⟩,?_,subInd _ sdiff_subset⟩
      · intro i hi
        exact ⟨a,mem_singleton_self _,(mem_filter.mp (mem_inter.mp hi).2).2⟩
      · intro i hi
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
        obtain ⟨j,hj,r⟩ := h _ hi
        exact ⟨j,(mem_insert.mp hj).resolve_left
          (fun e => hn (mem_filter.mpr ⟨mem_univ _,e ▸ r⟩)),r⟩
    unfold sumI
    rw [sum_mul_sum,← Finset.sum_product']
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zero_le))
    rw [sum_image inj.injOn]
    exact le_of_eq (sum_congr rfl fun S _ =>
      (Finset.prod_inter_mul_prod_sdiff S K (budget D)).symm)

def condition := ∀ A : D.E,
  (price D A).toReal ≤ D.mu A / indepSum D.adj D.mu A

lemma singleBound (h : condition D) (a : D.E) :
    price D a * sumI D {a} ≤ budget D a := by
  have p : price D a ≠ ⊤ := measure_ne_top _ _
  have nn : 0 ≤ indepSum D.adj D.mu a := sum_nonneg fun S _ => by
    split
    · exact prod_nonneg fun i _ => (D.muPos i).le
    · exact le_rfl
  have r : (price D a).toReal * indepSum D.adj D.mu a ≤ D.mu a := by
    rcases nn.eq_or_lt with e|e
    · rw [←e,mul_zero]; exact (D.muPos _).le
    · exact (le_div_iff₀ e).mp (h a)
  have u := ENNReal.ofReal_le_ofReal r
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal p,← oneI] at u
  exact u

lemma groupBound (h : condition D) (S : Family D) :
    weight D (price D) S * sumI D S ≤ weight D (budget D) S := by
  apply le_trans (mul_le_mul_right (branchLe D S) _)
  unfold weight
  rw [← prod_mul_distrib]
  exact Finset.prod_le_prod fun a _ => singleBound D h a

noncomputable def layer (S : Family D) : Operator D :=
  if h : IsIndependentSet D.adj S then
    S.noncommProd (gate D) (fun i hi j hj ne => gateComm D (h i hi j hj ne))
  else 1

lemma layerInsert {S : Family D} {a : D.E} (h : IsIndependentSet D.adj (insert a S)) (ha : a ∉ S) :
    layer D (insert a S) = gate D a * layer D S := by
  have hS : IsIndependentSet D.adj S :=
    fun i hi j hj => h _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)
  rw [layer,layer,dite_eq_left h,dite_eq_left hS]
  exact Finset.noncommProd_insert_of_notMem S a (gate D)
    (fun i hi j hj ne => gateComm D (h i hi j hj ne)) ha

lemma layerEmpty : layer D ∅ = 1 := by
  unfold layer
  split
  · exact Finset.noncommProd_empty _ _
  · rfl

lemma opMul (u v : Operator D) (f : Pay D) : (u * v) f = u (v f) := rfl

lemma layerMass {S : Family D} (h : IsIndependentSet D.adj S) (f : Pay D) :
    mass D (layer D S f) = weight D (price D) S * mass D f := by
  induction S using Finset.induction_on with
  | empty => rw [layerEmpty,weight,prod_empty,one_mul];rfl
  | insert i S hi ih =>
    have hS : IsIndependentSet D.adj S :=
      fun a ha b hb => h _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)
    rw [layerInsert D h hi,opMul,gateMass,ih hS,weight,weight,prod_insert hi,mul_assoc]

lemma layerComm {b : D.E} {S : Family D} (hb : apart D b S) :
    Commute (layer D S) (gate D b) := by
  unfold layer
  split
  · apply Finset.noncommProd_induction (p := fun f : Operator D => Commute f (gate D b))
    · exact fun _ _ h g => h.mul_left g
    · exact Commute.one_left _
    · exact fun i hi => gateComm D fun e => hb i hi (Or.inr e)
  · exact Commute.one_left _

lemma layerMono (S : Family D) : Monotone (layer D S) := by
  unfold layer
  split
  · apply Finset.noncommProd_induction
    · exact fun _ _ h g => h.comp g
    · exact fun _ _ h => h
    · exact fun i _ => gateMono D i
  · exact fun _ _ h => h

noncomputable def act : Witness D → Operator D
  | [] => 1
  | S :: l => act l * layer D S

lemma actComm {b : D.E} {l : Witness D} (h : free D b l) :
    Commute (act D l) (gate D b) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons S l ih =>
    rw [freeCons] at h
    exact (ih h.2).mul_left (layerComm D h.1)

lemma actMono (l : Witness D) : Monotone (act D l) := by
  induction l with
  | nil => exact fun _ _ e => e
  | cons S l ih => exact ih.comp (layerMono D S)

-- A witness lists the nonempty layers below a fixed root.
-- A layer is an independent set contained in the closed neighborhood
-- of its parent layer. Lists of length at most n form a finite set.
noncomputable def forest : ℕ → Family D → Finset (Witness D)
  | 0, _ => {[]}
  | n+1, P => insert [] (((children D P).erase ∅).biUnion fun S =>
      (forest n S).image (List.cons S))

lemma forestNil (n : ℕ) (P : Family D) : [] ∈ forest D n P := by
  cases n <;> simp [forest]

lemma forestCons {n : ℕ} {P S : Family D} {l : Witness D} :
    S::l ∈ forest D (n+1) P ↔
      S ≠ ∅ ∧ S ∈ children D P ∧ l ∈ forest D n S := by
  simp only [forest,mem_insert,List.cons_ne_nil,false_or,mem_biUnion,
    mem_erase,mem_image,List.cons.injEq]
  constructor
  · rintro ⟨U,⟨h,hU⟩,t,ht,rfl,rfl⟩
    exact ⟨h,hU,ht⟩
  · rintro ⟨h,hS,hl⟩
    exact ⟨S,⟨h,hS⟩,l,hl,rfl,rfl⟩

lemma forestLift {n : ℕ} {P Q : Family D} {l : Witness D} (h : l ∈ forest D n P)
    (sub : P ⊆ Q) : l ∈ forest D (n+1) Q := by
  induction n generalizing P Q l with
  | zero =>
    have : l = [] := by simpa [forest] using h
    rw [this];exact forestNil _ _ _
  | succ n ih =>
    cases l with
    | nil => exact forestNil _ _ _
    | cons S l =>
      obtain ⟨ne,hS,hl⟩ := (forestCons D).mp h
      exact (forestCons D).mpr ⟨ne,moreParent D hS sub,ih hl Subset.rfl⟩

lemma forestMass (hc : condition D) (n : ℕ) (P : Family D) (f : Pay D) :
    (∑ l ∈ forest D n P, mass D (act D l f)) ≤ sumI D P * mass D f := by
  induction n generalizing P f with
  | zero =>
    have le : 1 ≤ sumI D P := by
      have h := single_le_sum (f := weight D (budget D)) (fun _ _ => zero_le) (emptyChild D P)
      simpa [weight,sumI] using h
    rw [forest,sum_singleton,act]
    change mass D f ≤ _
    exact le_mul_of_one_le_left' le
  | succ n ih =>
    let T (S : Family D) := (forest D n S).image (List.cons S)
    have dis : ((children D P).erase ∅ : Set (Family D)).PairwiseDisjoint T := by
      intro S _ S' _ ne
      apply Finset.disjoint_left.mpr
      intro l hl hl'
      obtain ⟨r,_,rfl⟩ := mem_image.mp hl
      obtain ⟨r',_,e⟩ := mem_image.mp hl'
      exact ne (List.cons.inj e).1.symm
    have nil : [] ∉ ((children D P).erase ∅).biUnion T := by simp [T]
    rw [forest,sum_insert nil,sum_biUnion dis,sumI,← add_sum_erase _ _ (emptyChild D P),
      add_mul,Finset.sum_mul]
    apply add_le_add
    · simp [act,weight]; exact le_rfl
    apply Finset.sum_le_sum
    intro S hS
    have ind := ((childMem _ _ _).mp (mem_erase.mp hS).2).2
    unfold T
    rw [sum_image (fun _ _ _ _ e => (List.cons.inj e).2)]
    simp only [act,opMul]
    apply (ih S (layer D S f)).trans
    rw [layerMass _ ind,mul_left_comm,← mul_assoc]
    exact mul_le_mul_left (groupBound D hc S) _

-- Insert b just after the last layer with a conflict. This identifies
-- one canonical image even when b is independent of many labels.
noncomputable def addLabel (b : D.E) : Witness D → Witness D
  | [] => [{b}]
  | S::l => if free D b (S::l) then insert b S :: l else S :: addLabel b l

def occurs (b : D.E) (l : Witness D) := ∃ S ∈ l, b ∈ S

noncomputable def undo (b : D.E) : Witness D → Witness D
  | [] => []
  | S::l => if occurs D b l then S :: undo b l
    else if S.erase b = ∅ then [] else S.erase b :: l

lemma freeNot {b : D.E} {l : Witness D} (h : free D b l) : ¬occurs D b l := by
  rintro ⟨S,hS,hb⟩
  exact apartOut D (h S hS) hb

lemma labelIn (b : D.E) (l : Witness D) : occurs D b (addLabel D b l) := by
  induction l with
  | nil => exact ⟨{b},by simp [addLabel],mem_singleton_self _⟩
  | cons S l ih =>
    rw [addLabel]
    split
    · exact ⟨insert b S,List.mem_cons_self, mem_insert_self _ _⟩
    · obtain ⟨T,m,e⟩ := ih
      exact ⟨T,List.mem_cons_of_mem _ m,e⟩

lemma undoAdd {P : Family D} {n : ℕ} {l : Witness D} (b : D.E)
    (h : l ∈ forest D n P) : undo D b (addLabel D b l) = l := by
  induction l generalizing P n with
  | nil => simp [addLabel,undo,occurs]
  | cons S l ih =>
    cases n with
    | zero => simp [forest] at h
    | succ n =>
      obtain ⟨ne,_,hl⟩ := (forestCons D).mp h
      rw [addLabel]
      split
      · rename_i f
        obtain ⟨a,r⟩ := (freeCons D _ _ _).mp f
        rw [undo,ite_eq_right (freeNot D r),erase_insert (apartOut D a),ite_eq_right ne]
      · rw [undo,ite_eq_left (labelIn D b l),ih hl]

lemma undoFree {P : Family D} {n : ℕ} {l : Witness D} {b : D.E}
    (h : l ∈ forest D n P) (f : free D b l) : undo D b l = l := by
  cases l with
  | nil => rfl
  | cons S l =>
    cases n with
    | zero => simp [forest] at h
    | succ n =>
      obtain ⟨a,r⟩ := (freeCons D _ _ _).mp f
      rw [undo,ite_eq_right (freeNot D r),erase_eq_of_notMem (apartOut D a),
        ite_eq_right ((forestCons D).mp h).1]

lemma addValid {P : Family D} {n : ℕ} {l : Witness D} {b : D.E}
    (h : l ∈ forest D n P) (near : ¬free D b (P::l)) :
    addLabel D b l ∈ forest D (n+1) P ∧
    act D (addLabel D b l) = gate D b * act D l := by
  induction l generalizing P n with
  | nil =>
    have np : ¬apart D b P := fun u => near ((freeCons _ _ _ _).mpr
      ⟨u,by simp [free]⟩)
    have ch := addChild D (emptyChild D P) (b := b) (by simp [apart]) np
    have ind := ((childMem _ _ _).mp ch).2
    rw [addLabel]
    exact ⟨(forestCons _).mpr ⟨by simp,ch,forestNil _ _ _⟩,
      by
        change (1 : Operator D) * layer D (insert b ∅) = gate D b * 1
        rw [one_mul,layerInsert _ ind (notMem_empty _),layerEmpty]⟩
  | cons S l ih =>
    cases n with
    | zero => simp [forest] at h
    | succ n =>
      obtain ⟨ne,hS,hl⟩ := (forestCons D).mp h
      rw [addLabel]
      split
      · rename_i f
        have np : ¬apart D b P := fun u => near ((freeCons _ _ _ _).mpr ⟨u,f⟩)
        obtain ⟨a,r⟩ := (freeCons D _ _ _).mp f
        have ch := addChild D hS a np
        refine ⟨(forestCons _).mpr ⟨by simp,ch,forestLift D hl (subset_insert _ _)⟩,?_⟩
        rw [act,act,layerInsert _ ((childMem _ _ _).mp ch).2 (apartOut D a),
          ← mul_assoc,(actComm D r).eq,mul_assoc]
      · rename_i touched
        obtain ⟨m,e⟩ := ih hl touched
        exact ⟨(forestCons _).mpr ⟨ne,hS,m⟩,by rw [act,act,e,mul_assoc]⟩

noncomputable def witnessPay (a : D.E) (l : Witness D) : Pay D :=
  act D l (gate D a (unitPay D))

noncomputable def extendW (a b : D.E) (l : Witness D) : Witness D :=
  if free D b ({a}::l) then l else addLabel D b l

lemma extension {n : ℕ} {l : Witness D} (a b : D.E) (h : l ∈ forest D n {a}) :
    extendW D a b l ∈ forest D (n+1) {a} ∧
    undo D b (extendW D a b l) = l ∧
    gate D b (witnessPay D a l) ≤ witnessPay D a (extendW D a b l) := by
  rw [extendW]
  split
  · rename_i hfree
    obtain ⟨s,q⟩ := (freeCons _ _ _ _).mp hfree
    refine ⟨forestLift D h Subset.rfl,undoFree D h q,?_⟩
    have c := gateComm D (A := a) (B := b)
      (fun u => s a (mem_singleton_self _) (Or.inr u))
    have e := ((actComm D q).mul_left c).eq
    change (gate D b * (act D l * gate D a)) (unitPay D) ≤ _
    rw [←e]
    apply (actMono D l).comp (gateMono D a)
    change ∀ x, (gate D b (unitPay D)).val x ≤ 1
    intro x
    rw [gateOne]
    split <;> simp
  · rename_i g
    obtain ⟨m,e⟩ := addValid D h g
    exact ⟨m,undoAdd D b h,le_of_eq (by rw [witnessPay,witnessPay,e];rfl)⟩

noncomputable def potential (a : D.E) (n : ℕ) (x : D.Ω) : ℝ≥0∞ :=
  ∑ l ∈ forest D n {a}, (witnessPay D a l).val x

lemma potMeas (a : D.E) (n : ℕ) : Measurable (potential D a n) :=
  Finset.measurable_sum _ (fun l _ => (witnessPay D a l).property)

lemma potMass (a : D.E) (n : ℕ) (hc : condition D) :
    (∫⁻ x, potential D a n x ∂D.prob) ≤ budget D a := by
  rw [show potential D a n = fun x =>
    ∑ l ∈ forest D n {a}, (witnessPay D a l).val x from rfl,
    lintegral_finsetSum _ (fun l _ => (witnessPay D a l).property)]
  apply (forestMass D hc n {a} (gate D a (unitPay D))).trans
  rw [gateMass,unitMass,mul_one,mul_comm]
  exact singleBound D hc a

lemma payNil (a : D.E) (x : D.Ω) (hx : x ∈ D.event a) :
    (witnessPay D a []).val x = 1 := by
  change (gate D a (unitPay D)).val x = _
  rw [gateOne,ite_eq_left hx]

lemma bellman (a b : D.E) (n : ℕ) (x : D.Ω) (hx : x ∈ D.event b) :
    (if b = a then 1 else 0) + (∫⁻ y, potential D a n (D.resample x y b) ∂D.prob) ≤
      potential D a (n+1) x := by
  let S := forest D n {a}
  let T := forest D (n+1) {a}
  let e := extendW D a b
  let F (l : Witness D) := (witnessPay D a l).val x
  have sub : S.image e ⊆ T := by
    intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    exact (extension D a b hl).1
  have inj : Set.InjOn e S := by
    intro l hl r hr eq
    exact (extension D a b hl).2.1.symm.trans
      ((congrArg (undo D b) eq).trans (extension D a b hr).2.1)
  have le : (∫⁻ y, potential D a n (D.resample x y b) ∂D.prob) ≤ ∑ r ∈ S.image e, F r := by
    unfold potential
    have m (l : Witness D) (_ : l ∈ S) :
        Measurable (fun y => (witnessPay D a l).val (D.resample x y b)) :=
      (witnessPay D a l).property.comp
        ((measurableDraw D b).comp (measurable_const.prodMk measurable_id))
    rw [lintegral_finsetSum S m,sum_image inj]
    apply sum_le_sum
    intro l hl
    rw [← gateOn D b _ x hx]
    exact (extension D a b hl).2.2 x
  apply (add_le_add (le_refl _) le).trans
  by_cases eq : b = a
  · rw [ite_eq_left eq]
    have nit : [] ∉ S.image e := by
      intro m
      obtain ⟨l,_,m⟩ := mem_image.mp m
      have nf : ¬free D b ({a}::l) := fun f =>
        ((freeCons D _ _ _).mp f).1 a (mem_singleton_self _) (Or.inl eq)
      unfold e extendW at m
      rw [ite_eq_right nf] at m
      have o := labelIn D b l
      rw [m] at o
      simp [occurs] at o
    have sub' : insert [] (S.image e) ⊆ T := insert_subset (forestNil _ _ _) sub
    rw [← payNil D a x (eq ▸ hx)]
    change F [] + _ ≤ _
    rw [← sum_insert nit]
    exact sum_le_sum_of_subset_of_nonneg sub' (fun _ _ _ => zero_le)
  · rw [ite_eq_right eq,zero_add]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zero_le)

abbrev Tape := ℕ → D.Ω

-- The choice depends only on the finite pattern of violated events.
lemma chooseEq (x y : D.Ω) (h : ∀ a, x ∈ D.event a ↔ y ∈ D.event a) :
    D.step x = D.step y := by
  let pick (p : D.E → Prop) := if e : ∃ a, p a then some (Classical.choose e) else none
  have e : (fun a => x ∈ D.event a) = (fun a => y ∈ D.event a) :=
    funext fun a => propext (h a)
  exact congrArg pick e

lemma stepFiber (a : Option D.E) : MeasurableSet {x | D.step x = a} := by
  let cell (S : Family D) := {x | ∀ i, x ∈ D.event i ↔ i ∈ S}
  have hm (S : Family D) : MeasurableSet (cell S) := by
    unfold cell
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ S
    · simpa [hi] using D.measEvent i
    · convert (D.measEvent i).compl using 1
      ext x
      simp [hi]
  let good (S : Family D) := ∃ x ∈ cell S, D.step x = a
  have eq : {x | D.step x = a} = ⋃ S, ⋃ _ : good S, cell S := by
    ext x
    constructor
    · intro h
      let S := univ.filter (fun i => x ∈ D.event i)
      have hx : x ∈ cell S := by simp [cell,S]
      exact Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨⟨x,hx,h⟩,hx⟩⟩
    · intro h
      obtain ⟨S,hS⟩ := Set.mem_iUnion.mp h
      obtain ⟨⟨y,hy,he⟩,hx⟩ := Set.mem_iUnion.mp hS
      exact (chooseEq D x y (fun i => (hx i).trans (hy i).symm)).trans he
  rw [eq]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => hm S

noncomputable def updateD (a : Option D.E) (p : D.Ω × D.Ω) :=
  match a with
  | none => p.1
  | some b => redraw D b p

noncomputable def transition (p : D.Ω × D.Ω) := updateD D (D.step p.1) p

lemma transitionMeas : Measurable (transition D) := by
  have h (a : Option D.E) : Measurable (updateD D a) := by
    cases a with
    | none => exact measurable_fst
    | some b => exact measurableDraw D b
  intro S hs
  have eq : (transition D) ⁻¹' S = ⋃ a, (Prod.fst ⁻¹' {x | D.step x = a}) ∩
      (updateD D a ⁻¹' S) := by
    ext p
    simp [transition]
  rw [eq]
  exact MeasurableSet.iUnion fun a => (measurable_fst (stepFiber D a)).inter (h a hs)

noncomputable def state : ℕ → Tape D → D.Ω
  | 0, r => r 0
  | n+1, r => transition D (state n r,r (n+1))

lemma stateMeas (n : ℕ) : Measurable (state D n) := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih => exact (transitionMeas D).comp (ih.prodMk (measurable_pi_apply _))

lemma stateDepends (n : ℕ) {r s : Tape D} (h : ∀ i ≤ n, r i = s i) :
    state D n r = state D n s := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [state,state,h (n+1) le_rfl,ih (fun i hi => h i (by omega))]

lemma stateSpec (r : Tape D) (n : ℕ) : D.run r n = some (state D n r) ∨
    (D.run r n = none ∧ D.step (state D n r) = none) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [MTSetup.run,state]
    rcases ih with h|⟨h,e⟩
    · cases e : D.step (state D n r) with
      | none => right; simp [h,transition,e,updateD]
      | some b => left; simp [h,transition,e,updateD,redraw]
    · right; simp [h,transition,e,updateD]

lemma actual (r : Tape D) (n : ℕ) : D.resampledAt r (n+1) = D.step (state D n r) := by
  rw [MTSetup.resampledAt]
  rcases stateSpec D r n with h|⟨h,e⟩
  · rw [h]
  · rw [h,e]

lemma stateIndep (n : ℕ) :
    IndepFun (state D n) (fun r : Tape D => r (n+1)) D.randMeasure := by
  let S := range (n+1)
  let T : Finset ℕ := {n+1}
  let w : S := ⟨0,mem_range.mpr (by omega)⟩
  let u : T := ⟨n+1,mem_singleton_self _⟩
  let loc (k : ℕ) : S := if h : k ∈ S then ⟨k,h⟩ else w
  let extR (x : S → D.Ω) : Tape D := fun k => x (loc k)
  have extMeas : Measurable extR := Measurable.of_eval fun _ => measurable_pi_apply _
  have eq : state D n = (state D n ∘ extR) ∘ (fun r : Tape D => fun i : S => r i.val) := by
    funext r
    apply stateDepends D n
    intro i hi
    have e : i ∈ S := mem_range.mpr (by omega)
    simp [extR,loc,e]
  have indep : iIndepFun (fun k : ℕ => fun r : Tape D => r k) D.randMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ => D.prob) (X := fun _ x => x)
      (fun _ => measurable_id)
  have dis : Disjoint S T := by simp [S,T]
  have p := indep.indepFun_finset S T dis (fun _ => measurable_pi_apply _)
  rw [eq]
  exact p.comp ((stateMeas D n).comp extMeas) (measurable_pi_apply u)

lemma tapeLaw (i : ℕ) : D.randMeasure.map (fun r => r i) = D.prob :=
  Measure.infinitePi_map_eval (fun _ : ℕ => D.prob) i

lemma oneFresh (n : ℕ) (g : D.Ω × D.Ω → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ r, g (state D n r,r (n+1)) ∂D.randMeasure) =
      ∫⁻ r, ∫⁻ y, g (state D n r,y) ∂D.prob ∂D.randMeasure := by
  have hm := stateMeas D n
  have hy : Measurable (fun r : Tape D => r (n+1)) := measurable_pi_apply _
  have e := (stateIndep D n).map_prod_eq_prod_map_map hm.aemeasurable hy.aemeasurable
  rw [← lintegral_map hg (hm.prodMk hy),e,tapeLaw,lintegral_prod _ hg.aemeasurable,
    lintegral_map hg.lintegral_prod_right' hm]

noncomputable def expense (a : D.E) (t : ℕ) (r : Tape D) : ℝ≥0∞ :=
  if D.step (state D t r) = some a then 1 else 0

lemma expenseMeas (a : D.E) (t : ℕ) : Measurable (expense D a t) :=
  measurable_one.ite ((stateMeas D t) (stepFiber D (some a))) measurable_zero

lemma nextBudget (a : D.E) (n : ℕ) (x : D.Ω) :
    (if D.step x = some a then 1 else 0) +
      (∫⁻ y, potential D a n (transition D (x,y)) ∂D.prob) ≤ potential D a (n+1) x := by
  cases e : D.step x with
  | none =>
    simp only [transition,e,updateD,reduceCtorEq,↓reduceIte,zero_add,lintegral_const,
      measure_univ,mul_one]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => forestLift D h Subset.rfl)
      (fun _ _ _ => zero_le)
  | some b =>
    have hx : x ∈ D.event b := by
      unfold MTSetup.step at e
      split at e
      · rename_i h
        exact Option.some.inj e ▸ Classical.choose_spec h
      · contradiction
    simp only [transition,e,updateD,redraw,Option.some.injEq]
    exact bellman D a b n x hx

noncomputable def running (a : D.E) (t n : ℕ) :=
  ∫⁻ r, potential D a n (state D t r) ∂D.randMeasure

lemma oneCharge (a : D.E) (n t : ℕ) :
    (∫⁻ r, expense D a t r ∂D.randMeasure) + running D a (t+1) n ≤ running D a t (n+1) := by
  let g := potential D a n ∘ transition D
  have hg : Measurable g := (potMeas D a n).comp (transitionMeas D)
  have eq : running D a (t+1) n = ∫⁻ r, g (state D t r,r (t+1)) ∂D.randMeasure := rfl
  rw [eq,oneFresh D _ _ hg,← lintegral_add_left (expenseMeas D a t)]
  exact lintegral_mono fun r => nextBudget D a n _

lemma manyCharge (a : D.E) (t n : ℕ) :
    (∑ i ∈ range t, ∫⁻ r, expense D a i r ∂D.randMeasure) + running D a t n ≤
      running D a 0 (t+n) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,add_assoc,show t+1+n = t+(n+1) by omega]
    exact (add_le_add (le_refl _) (oneCharge D a n t)).trans (ih (n+1))

lemma countEq (a : D.E) (r : Tape D) :
    D.countA r a = ∑' i, expense D a i r := by
  rw [MTSetup.countA,tsum_eq_zero_add' CompleteLattice.summable]
  simp only [show D.resampledAt r 0 = none from rfl,reduceCtorEq,↓reduceIte,zero_add,actual,expense]

lemma countMeas (a : D.E) : Measurable (fun r => D.countA r a) := by
  simp_rw [countEq D a]
  exact Measurable.tsum fun i => expenseMeas D a i

lemma countBound (hc : condition D) (a : D.E) :
    D.expectedCount a ≤ budget D a := by
  rw [MTSetup.expectedCount]
  simp_rw [countEq D a]
  rw [lintegral_tsum (fun i => (expenseMeas D a i).aemeasurable),ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro t
  apply (le_add_right (le_refl _) : _ ≤ _ + running D a t 0).trans
  apply (manyCharge D a t 0).trans
  have h : Measurable (fun r : Tape D => r 0) := measurable_pi_apply _
  have e := lintegral_map (μ := D.randMeasure) (potMeas D a t) h
  rw [tapeLaw] at e
  exact le_trans (le_of_eq e.symm) (potMass D a t hc)

lemma byEvent (r : Tape D) : D.totalCount r = ∑ a, D.countA r a := by
  have e : (∑' a, D.countA r a) = ∑ a, D.countA r a := tsum_fintype _
  rw [MTSetup.totalCount,← e]
  unfold MTSetup.countA
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro t
  rw [tsum_fintype]
  cases D.resampledAt r t <;> simp

lemma totalBound (hc : condition D) : D.expectedTotal ≤ ∑ a, budget D a := by
  rw [MTSetup.expectedTotal]
  simp_rw [byEvent D]
  rw [lintegral_finsetSum _ (fun a _ => countMeas D a)]
  exact sum_le_sum fun a _ => countBound D hc a

lemma avoidance (hc : condition D) : ∃ x : D.Ω, ∀ a, x ∉ D.event a := by
  by_contra! h
  have forever (r : Tape D) : D.totalCount r = ⊤ := by
    have step (t : ℕ) : (D.resampledAt r (t+1)).isSome = true := by
      rw [actual,MTSetup.step,dite_eq_left (h _)]
      rfl
    rw [MTSetup.totalCount,tsum_eq_zero_add' CompleteLattice.summable]
    simp only [step,↓reduceIte,ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
      add_top]
  have ht : D.expectedTotal = ⊤ := by simp [MTSetup.expectedTotal,forever]
  have fin : (∑ a, budget D a) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  exact fin (top_unique (ht ▸ totalBound D hc))

theorem prove_claim_1 : Audit.A7286.claim_1 := by
  intro M h
  exact ⟨avoidance M h,countBound M h,totalBound M h⟩

end Sub.S8475
