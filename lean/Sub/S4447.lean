import Audit.A4292
import Audit.A4292s37

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4447

open Audit.A4292.Friedman0405020WalkReadback
open Audit.A4292.Friedman0405020LateReadback (walkFeasible initialNaming evaluateExpansion coefficientHasSumEq17 polynomialExpansionCoefficients17)
open Audit.A4292s37 Finset
open scoped Classical

variable {d k n m : ℕ}

def other (w : WordD d k) : Word (d/2) k := fun i => ((w i).1,!(w i).2)

theorem other_source (w : WordD d k) (t : Visits k n) (i : Fin k) :
    source (other w) t i = t (entry w i) := by
  unfold source other entry
  cases (w i).2 <;> rfl

theorem other_target (w : WordD d k) (t : Visits k n) (i : Fin k) :
    target (other w) t i = t (exitPos w i) := by
  unfold target other exitPos
  cases (w i).2 <;> rfl

theorem other_feasible (w : WordD d k) (t : Visits k n) :
    walkFeasible (other w) t ↔ ∃ g, follows w t g := by
  unfold walkFeasible follows
  simp only [other_source,other_target]
  rfl

theorem same_rows (t : Visits k n) (i j : Fin (k+1)) :
    shape t i = shape t j ↔ t i = t j := by
  constructor
  · intro h
    exact (congrFun h j).mpr rfl
  · intro h
    funext l
    unfold shape
    rw [h]

theorem count_classes {ι α β : Type} (f : ι → α) (g : ι → β)
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : Set.range f ≃ Set.range g, ∀ i, e ⟨f i,i,rfl⟩ = ⟨g i,i,rfl⟩ := by
  choose idx hx using (show ∀ u : Set.range f, ∃ i, f i = u.val from fun u => u.property)
  let T : Set.range f → Set.range g := fun u => ⟨g (idx u),idx u,rfl⟩
  have app (i) : T ⟨f i,i,rfl⟩ = ⟨g i,i,rfl⟩ :=
    Subtype.ext ((h _ _).mp (hx _))
  have hj : Function.Injective T := by
    intro u v eq
    exact Subtype.ext ((hx _).symm.trans (((h _ _).mpr (congrArg Subtype.val eq)).trans (hx _)))
  have hs : Function.Surjective T := by
    rintro ⟨_,i,rfl⟩
    exact ⟨_,app i⟩
  exact ⟨Equiv.ofBijective T ⟨hj,hs⟩,app⟩

theorem count_image {ι α β : Type} [Fintype ι] [DecidableEq β]
    (f : ι → α) (g : ι → β) (h : ∀ i j, f i = f j ↔ g i = g j) (t : Finset ι) :
    Nat.card (f '' (t : Set ι)) = (t.image g).card := by
  obtain ⟨e,_⟩ := count_classes (fun i : t => f i) (fun i : t => g i) (fun a b => h _ _)
  have eq := Nat.card_congr e
  have a (Y : Type) (p : ι → Y) : Set.range (fun i : t => p i) = p '' (t:Set ι) := by
    ext x
    simp
  rw [a,a] at eq
  refine eq.trans ?_
  rw [←Finset.coe_image,Nat.card_coe_set_eq,Set.ncard_coe_finset]

theorem same_vertices (t : Visits k n) : vertices (shape t) = visited t := by
  have h := count_image (shape t) t (same_rows t) univ
  simpa [vertices,visited] using h

theorem same_inputs (w : WordD d k) (t : Visits k n) (j : Fin (d/2)) :
    inputs w (shape t) j = prescribed (other w) t j := by
  have h := count_image (fun i => shape t (entry w i)) (source (other w) t)
    (by intro i j; rw [other_source,other_source];exact same_rows _ _ _) (stepPositions (other w) j)
  have e : ({i | (w i).1 = j} : Set (Fin k)) = ↑(stepPositions (other w) j) := by
    ext i
    exact (show (w i).1 = j ↔ i ∈ stepPositions (other w) j from
      ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩)
  unfold inputs
  rw [e]
  exact h

theorem same_order (w : WordD d k) (t : Visits k n) :
    orderW w (shape t) = order (other w) t := by
  simp only [orderW,edges,same_inputs,same_vertices,order,forced]

theorem extend_matching {I : Type} {N : Type} [Finite N] (f g : I → N)
    (h : ∀ i j, f i = f j ↔ g i = g j) : ∃ p : Equiv.Perm N, ∀ i, p (f i) = g i := by
  obtain ⟨e,he⟩ := count_classes f g h
  refine ⟨Equiv.extendSubtype e,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (show f i ∈ Set.range f from ⟨i,rfl⟩),he]
 
theorem move_follows (w : WordD d k) (t : Visits k n) (u : Visits k m)
    (h : shape t = shape u) (g : SymDraw d n) (hg : follows w t g) :
    ∃ f, follows w u f := by
  have same (i j) : t i = t j ↔ u i = u j := Iff.of_eq (congrFun (congrFun h i) j)
  have aux (j : Fin (d/2)) : ∃ p : Equiv.Perm (Fin m),
      ∀ i : {i | (w i).1 = j}, p (u (entry w i.val)) = u (exitPos w i.val) := by
    refine extend_matching (fun i : {i | (w i).1 = j} => u (entry w i.val))
      (fun i => u (exitPos w i.val)) ?_
    intro i l
    have ei := hg i.val
    have el := hg l.val
    rw [i.property] at ei
    rw [l.property] at el
    rw [←same,←same,←ei,←el,(g j).injective.eq_iff]
  choose f hf using aux
  exact ⟨f,fun i => hf _ ⟨i,rfl⟩⟩

theorem first_naming (t : Visits k n) : ∃ u : Visits k (k+1), initialNaming u ∧ shape u = shape t := by
  let C (i : Fin (k+1)) := univ.filter fun j => t j = t i
  have ne (i) : (C i).Nonempty := ⟨i,by simp [C]⟩
  let a := fun i => (C i).min' (ne i)
  have atA (i) : t (a i) = t i := (mem_filter.mp ((C i).min'_mem (ne i))).2
  have before (i) : a i ≤ i := min'_le _ _ (by simp [C])
  have consis (i j) : a i = a j ↔ t i = t j := by
    refine ⟨fun h => (atA i).symm.trans ((congrArg t h).trans (atA j)),fun h => ?_⟩
    have w : C i = C j := by simp [C,h]
    exact le_antisymm (min'_le _ _ (by rw [w];exact min'_mem _ _))
      (min'_le _ _ (by rw [←w];exact min'_mem _ _))
  let S := univ.image a
  let b := S.orderIsoOfFin rfl
  have hS : S.card ≤ k+1 := by simpa using (card_image_le (f:=a) (s:=univ))
  let loc (i) : S := ⟨a i,mem_image_of_mem _ (mem_univ _)⟩
  let u := fun i => Fin.castLE hS (b.symm (loc i))
  refine ⟨u,?_,?_⟩
  · intro i v hv
    let z : Fin S.card := ⟨v.val,hv.trans (b.symm (loc i)).isLt⟩
    have hz : b z < loc i := by
      rw [←b.lt_symm_apply]
      exact hv
    obtain ⟨j,_,hj⟩ := mem_image.mp (b z).property
    have eq : loc (b z).val = b z := by
      apply Subtype.ext
      change a (b z).val = (b z).val
      rw [←hj]
      exact (consis _ _).mpr (atA j)
    refine ⟨(b z).val,le_trans (show (b z).val ≤ a i from hz.le) (before i),?_⟩
    unfold u
    rw [eq,OrderIso.symm_apply_apply]
    exact Fin.ext rfl
  · funext i j
    apply propext
    change u i = u j ↔ t i = t j
    rw [←consis]
    simp only [u,Fin.castLE_injective _ |>.eq_iff,b.symm.injective.eq_iff,loc,Subtype.mk.injEq]

theorem same_prob (w : WordD d k) (t : Visits k n) : chance w t = walkProbability (other w) t := by
  let A := fun j => satisfying (other w) t j
  have mapOK (g : SymDraw d n) : follows w t g ↔ ∀ j, g j ∈ A j := by
    constructor
    · intro h j
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i hi
      have a : (w i).1 = j := (mem_filter.mp hi).2
      rw [other_source,other_target,←a]
      exact h _
    · intro h i
      have b := (mem_filter.mp (h (w i).1)).2 i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      rw [other_source,other_target] at b
      exact b
  have eq : (univ.filter (follows w t)).card = ∏ j, (A j).card := by
    let e : {g // follows w t g} ≃ (∀ j, A j) :=
      ⟨fun g j => ⟨g.val j,(mapOK _).mp g.property j⟩,
        fun a => ⟨fun j => (a j).val,(mapOK _).mpr (fun j => (a j).property)⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [←Fintype.card_subtype,Fintype.card_congr e,Fintype.card_pi]
    exact prod_congr rfl (fun j _ => Fintype.card_coe (A j))
  unfold chance walkProbability
  rw [eq,Finset.prod_div_distrib]
  simp [SymDraw,Fintype.card_perm,A]

theorem same_chance (w : WordD d k) (t u : Visits k n) (h : shape t = shape u) :
    chance w t = chance w u := by
  obtain ⟨p,hp⟩ := extend_matching t u (fun i j => Iff.of_eq (congrFun (congrFun h i) j))
  let e : SymDraw d n ≃ SymDraw d n := Equiv.piCongrRight fun _ => (MulAut.conj p).toEquiv
  have valid (g : SymDraw d n) : follows w t g ↔ follows w u (e g) := by
    unfold follows
    refine forall_congr' fun i => ?_
    rw [←hp,←hp]
    change _ ↔ (p * g _ * p⁻¹) (p _) = p _
    simp
  have bij := e.subtypeEquiv valid
  have eq := Fintype.card_congr bij
  simp only [Fintype.card_subtype] at eq
  unfold chance
  rw [eq]

theorem shape_count (t : Visits k n) :
    (univ.filter fun u : Visits k n => shape u = shape t).card = n.descFactorial (visited t) := by
  let f := Set.rangeFactorization t
  let T : (Set.range t ↪ Fin n) → {u : Visits k n // shape u = shape t} := fun e =>
    ⟨fun i => e (f i),by
      funext i j
      exact propext (e.injective.eq_iff.trans Subtype.ext_iff)⟩
  have hj : Function.Injective T := by
    intro a b h
    apply Function.Embedding.ext
    intro z
    obtain ⟨i,rfl⟩ := Set.rangeFactorization_surjective (f:=t) z
    exact congrFun (congrArg Subtype.val h) i
  have hs : Function.Surjective T := by
    rintro ⟨u,hu⟩
    obtain ⟨e,he⟩ := count_classes t u
      (fun i j => Iff.of_eq (congrFun (congrFun hu.symm i) j))
    let b : Set.range t ↪ Fin n :=
      e.toEmbedding.trans (Function.Embedding.subtype _)
    exact ⟨b,Subtype.ext (funext fun i => congrArg Subtype.val (he i))⟩
  have hv : Fintype.card (Set.range t) = visited t := by
    rw [←Nat.card_eq_fintype_card]
    obtain ⟨e,_⟩ := count_classes (shape t) t (same_rows t)
    exact (Nat.card_congr e).symm.trans (same_vertices t)
  have z := Fintype.card_congr (Equiv.ofBijective T ⟨hj,hs⟩)
  rw [Fintype.card_embedding_eq,Fintype.card_fin,hv,Fintype.card_subtype] at z
  exact z.symm

theorem sym_chance_eq (w : WordD d k) (t : Visits k n) :
    symChance w (shape t) n = symmetrized (other w) t := by
  unfold symChance symmetrized
  rw [sum_congr (s₂:=univ.filter fun u : Visits k n => shape u = shape t)
    (g:=fun _ => chance w t) rfl (fun u hu => same_chance w u t (mem_filter.mp hu).2)]
  rw [sum_const,nsmul_eq_mul,shape_count,same_prob]

theorem lifted_eq (w : WordD d k) (t : Visits k (k+1)) (h : k+1 ≤ n) :
    symChance w (shape t) n = symmetrized (other w) (Fin.castLE h ∘ t) := by
  rw [←sym_chance_eq]
  have eq : shape (Fin.castLE h ∘ t) = shape t := by
    funext i j
    exact propext (Fin.castLE_injective h).eq_iff
  rw [eq]

open Filter
open scoped Topology

theorem zero_head (a : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, HasSum (fun i : ℕ => a i/(n:ℝ)^i) 0) : a 0 = 0 := by
  obtain ⟨N,hN,hp⟩ := (h.and (eventually_gt_atTop 0)).exists
  let f (n i : ℕ) := a i / (n:ℝ)^i
  let g (i : ℕ) := if i = 0 then a 0 else 0
  have a1 (i) : Tendsto (fun n => f n i) atTop (𝓝 (g i)) := by
    by_cases hi : i = 0
    · subst i
      simp [f,g]
    · simp only [g,ite_eq_right hi]
      exact ((tendsto_pow_atTop hi).comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have a2 : ∀ᶠ n in atTop, ∀ i, ‖f n i‖ ≤ ‖f N i‖ := by
    filter_upwards [eventually_ge_atTop N] with n hn
    intro i
    simp only [f,norm_div,norm_pow,Real.norm_natCast]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _)
  have a3 := tendsto_tsum_of_dominated_convergence hN.summable.norm a1 a2
  have eq : (∑' i, g i) = a 0 := by simp [g]
  rw [eq] at a3
  exact tendsto_nhds_unique_of_eventuallyEq a3 tendsto_const_nhds
    (h.mono fun _ ht => ht.tsum_eq)

theorem power_unique (a b : ℕ → ℝ) (F : ℕ → ℝ)
    (ha : ∀ᶠ n : ℕ in atTop, HasSum (fun i : ℕ => a i / (n:ℝ)^i) (F n))
    (hb : ∀ᶠ n : ℕ in atTop, HasSum (fun i : ℕ => b i / (n:ℝ)^i) (F n)) : a = b := by
  let c := fun i => a i - b i
  have hz : ∀ᶠ n : ℕ in atTop, HasSum (fun i : ℕ => c i / (n:ℝ)^i) 0 := by
    filter_upwards [ha,hb] with n h1 h2
    simpa [c,sub_div] using h1.sub h2
  funext i
  apply sub_eq_zero.mp
  change c i = 0
  induction i using Nat.strong_induction_on with
  | ind k ih =>
    have z : ∀ᶠ n : ℕ in atTop, HasSum (fun i : ℕ => c (i+k)/(n:ℝ)^i) 0 := by
      filter_upwards [hz,eventually_gt_atTop 0] with n hn hn0
      have hp : ∑ i ∈ range k, c i/(n:ℝ)^i = 0 :=
        sum_eq_zero fun i hi => by rw [ih i (mem_range.mp hi),zero_div]
      have hh := (hasSum_nat_add_iff' k).mpr hn
      rw [hp,sub_zero] at hh
      have e := hh.mul_left ((n:ℝ)^k)
      rw [mul_zero] at e
      apply e.congr_fun
      intro i
      rw [pow_add]
      field_simp
    simpa using zero_head (fun i => c (i+k)) z

theorem evaluation (p : PolySeq d) (w : WordD d k) (t : Visits k n) (i : ℕ) :
    atInputs p i w (shape t) = evaluateExpansion (p i) (other w) t := by
  unfold atInputs evaluateExpansion
  congr 2
  funext v
  cases v with
  | none => exact congrArg Nat.cast (same_vertices t)
  | some j => exact congrArg Nat.cast (same_inputs w t j)

theorem value_identity (hs : 0 < d/2) (hk : 0 < k) (p : PolySeq d) (hp : expands p)
    (w : WordD d k) (t : Visits k (k+1)) (ht : walkFeasible (other w) t) :
    (fun i => atInputs p i w (shape t)) = coefficient (other w) t := by
  have ok : possible w (shape t) := by
    obtain ⟨g,hg⟩ := (other_feasible w t).mp ht
    exact ⟨_,t,g,rfl,hg⟩
  refine power_unique _ _ _ (hp k hk w (shape t) ok) ?_
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  rw [lifted_eq w t hn,same_order]
  exact coefficientHasSumEq17 hs hk hn _ t ht

def TypedExpansion (s : ℕ) : Prop :=
  ∃ P : ℕ → MvPolynomial (Option (Fin s)) ℝ,
    (∀ i, (P i).totalDegree ≤ 2*i) ∧
    ∀ k : ℕ, 0 < k → ∀ (w : Word s k) (t : Itinerary (k+1) k), walkFeasible w t →
      (∀ i, evaluateExpansion (P i) w t = coefficient w t i) ∧
      ∃ N : ℕ, ∀ n : ℕ, ∀ hn : k+1 ≤ n, N ≤ n →
        HasSum (fun i : ℕ => evaluateExpansion (P i) w t/(n : ℝ)^i)
          (symmetrized w (Fin.castLE hn ∘ t)*(n : ℝ)^(order w t))

theorem to_expansion (h : TypedExpansion (d/2)) : ∃ p : PolySeq d, expands p := by
  obtain ⟨P,_,ht⟩ := h
  refine ⟨P,?_⟩
  rintro k hk w _ ⟨n,t,g,rfl,hg⟩
  obtain ⟨u,_,hu⟩ := first_naming t
  have ok := (other_feasible w u).mpr (move_follows w t u hu.symm g hg)
  obtain ⟨N,hN⟩ := (ht k hk (other w) u ok).2
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (k+1)] with m hm hkm
  rw [←hu,lifted_eq w u hkm,same_order]
  exact (hN m hkm hm).congr_fun (fun i => by rw [evaluation])

theorem get_expansion (hd : 0 < d/2) : ∃ p : PolySeq d, expands p := by
  apply to_expansion
  obtain ⟨q,deg,val⟩ := polynomialExpansionCoefficients17 (d/2)
  refine ⟨q,deg,?_⟩
  intro k hk w t ht
  refine ⟨val _ _ _ _,k+1,?_⟩
  intro n hn _
  exact (coefficientHasSumEq17 hd hk hn _ _ ht).congr_fun (fun i => by rw [val])

theorem feasible_iff (w : WordD d k) (t : Visits k n) :
    0 < walkProbability (other w) t ↔ possible w (shape t) := by
  rw [←same_prob]
  have den : 0 < (Fintype.card (SymDraw d n) : ℝ) := by
    have : Nonempty (SymDraw d n) := ⟨fun _ => 1⟩
    positivity
  rw [chance,lt_div_iff₀ den,zero_mul,Nat.cast_pos,card_pos]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨_,_,_,rfl,(mem_filter.mp hg).2⟩
  · rintro ⟨m,u,g,h,hg⟩
    obtain ⟨p,hp⟩ := move_follows w u t h g hg
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩

variable {s : ℕ}

def longer (w : Word s (k+1)) : Word s (k+2) :=
  Fin.cons (α:=fun _ => Letter s) (w 0).reverse w

def detour (t : Itinerary n (k+1)) : Itinerary n (k+2) :=
  Fin.cons (α:=fun _ => Fin n) (t (Fin.succ 0)) t

def oldStep (i : Fin (k+2)) : Fin (k+1) :=
  Fin.cons (α:=fun _ => Fin (k+1)) 0 id i

theorem detour_inj : Function.Injective (detour (n:=n) (k:=k)) := by
  intro a b e
  funext i
  simpa [detour] using congrFun e i.succ

theorem detour_slot (w : Word s (k+1)) (t : Itinerary n (k+1)) (i : Fin (k+2)) :
    (longer w i).1 = (w (oldStep i)).1 ∧
    source (longer w) (detour t) i = source w t (oldStep i) ∧
    target (longer w) (detour t) i = target w t (oldStep i) := by
  cases i using Fin.cases with
  | zero =>
    cases he : (w 0).2 <;>
      simp [source,target,longer,detour,oldStep,Letter.reverse,he]
  | succ i =>
    simp [source,target,longer,detour,oldStep,Fin.castSucc_succ]

theorem detour_visited (t : Itinerary n (k+1)) : visited (detour t) = visited t := by
  unfold visited
  congr 1
  ext x
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact ⟨Fin.succ 0,by simp [detour]⟩
    | succ i => exact ⟨i,by simp [detour]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.succ,by simp [detour]⟩

theorem detour_prescribed (w : Word s (k+1)) (t : Itinerary n (k+1)) (j : Fin s) :
    prescribed (longer w) (detour t) j = prescribed w t j := by
  unfold prescribed
  congr 1
  ext x
  simp only [stepPositions,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨ha,hb,_⟩ := detour_slot w t i
    exact ⟨oldStep i,ha.symm.trans hi,hb.symm⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨ha,hb,_⟩ := detour_slot w t i.succ
    simp only [oldStep,Fin.cons_succ,id] at ha hb
    exact ⟨i.succ,ha.trans hi,hb⟩

theorem detour_order (w : Word s (k+1)) (t : Itinerary n (k+1)) :
    order (longer w) (detour t) = order w t := by
  simp only [order,forced,detour_visited,detour_prescribed]

theorem detour_satisfying (w : Word s (k+1)) (t : Itinerary n (k+1)) (j : Fin s) :
    satisfying (longer w) (detour t) j = satisfying w t j := by
  ext p
  simp only [satisfying,stepPositions,mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    obtain ⟨ha,hb,hc⟩ := detour_slot w t i.succ
    simp only [oldStep,Fin.cons_succ,id] at ha hb hc
    rw [←hb,←hc]
    exact h _ (ha.trans hi)
  · intro h i hi
    obtain ⟨ha,hb,hc⟩ := detour_slot w t i
    rw [hb,hc]
    exact h _ (ha.symm.trans hi)

theorem detour_prob (w : Word s (k+1)) (t : Itinerary n (k+1)) :
    walkProbability (longer w) (detour t) = walkProbability w t := by
  simp only [walkProbability,detour_satisfying]

theorem point_values (hd : 0 < d/2) (hk : 0 < k) (p : PolySeq d) (hp : expands p)
    (w : WordD d k) (t : Visits k n) (ht : ∃ g, follows w t g) (i : ℕ) :
    atInputs p i w (shape t) = coefficient (other w) t i := by
  obtain ⟨g,hg⟩ := ht
  obtain ⟨u,_,hu⟩ := first_naming t
  have ok := (other_feasible w u).mpr (move_follows _ _ _ hu.symm g hg)
  have h := congrFun (value_identity hd hk p hp w u ok) i
  have eq : visited t = visited u := by rw [←same_vertices,←same_vertices,hu]
  have ee (j) : prescribed (other w) t j = prescribed (other w) u j := by
    rw [←same_inputs,←same_inputs,hu]
  change atInputs p i w (shape u) = _ at h
  rw [←hu,h]
  unfold coefficient
  simp only [eq,ee]

noncomputable def error_bound (n k q : ℕ) : ℝ :=
  Real.exp (((q+1:ℕ):ℝ)*k/((n:ℝ)-k)) * (k:ℝ)^(2*q+2)

def valid_error (w : Word s k) (t : Itinerary n k) (q : ℕ) :=
  ∃ err : ℝ, symmetrized w t = (n:ℝ)^(-order w t) *
    ((∑ i ∈ range (q+1), coefficient w t i/(n:ℝ)^i) + err/(n:ℝ)^(q+1)) ∧
    |err| ≤ error_bound n k q

theorem detour_bound (k q : ℕ) :
    error_bound (k+1) (k+2) q ≤ error_bound (k+1) (k+1) q := by
  let x := ((k+2:ℕ):ℝ)
  let y := ((k+1:ℕ):ℝ)
  have hx : 2 ≤ x := by unfold x;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hy : x = y+1 := by unfold x y;push_cast;ring
  have h4 : 4 ≤ Real.exp x := by
    have u := Real.add_one_le_exp (x/2)
    rw [show x = x/2+x/2 by ring,Real.exp_add]
    nlinarith
  have aux : Real.exp (-x) * x^2 ≤ y^2 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg y)]
  unfold error_bound
  change Real.exp (((q+1:ℕ):ℝ)*x/(y-x))*x^(2*q+2) ≤ Real.exp (((q+1:ℕ):ℝ)*y/(y-y))*y^(2*q+2)
  rw [sub_self,div_zero,Real.exp_zero,one_mul,show y-x = -1 by linarith,
    div_neg,div_one,←mul_neg,Real.exp_nat_mul,show 2*q+2 = 2*(q+1) by omega,
    pow_mul,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) aux _

theorem off_diag (h : Audit.A4292s37.claim_1) (hs : 0 < s)
    (hn : 0 < n) (hk : 0 < k) (hkn : k ≠ n)
    (w : Word s k) (t : Itinerary n k) (hw : 0 < walkProbability w t) (q : ℕ) :
    valid_error w t q := by
  have aux (d : ℕ) (hd : 0 < d) (he : Even d) (u : Word (d/2) k)
      (hu : 0 < walkProbability u t) : valid_error u t q := by
    let v : WordD d k := fun i => ((u i).1,!(u i).2)
    have eq : other v = u := by funext i; simp [other,v]
    have hd' : 0 < d/2 := by have := Nat.even_iff.mp he;omega
    obtain ⟨p,hp⟩ := get_expansion (d:=d) hd'
    rw [←eq,feasible_iff] at hu
    obtain ⟨m,a,g,eg,hg⟩ := hu
    have ht := move_follows v a t eg g hg
    have key := h d hd he p hp k n hk hn hkn v t ht q
    simp only [sym_chance_eq,same_order,point_values hd' hk p hp v t ht,eq] at key
    simpa only [valid_error,error_bound,Nat.cast_add,Nat.cast_one] using key
  have allW := aux (2*s) (by omega) (even_two_mul s)
  rw [show 2*s/2 = s by omega] at allW
  exact allW w hw

theorem diagonal (h : Audit.A4292s37.claim_1) (hs : 0 < s)
    (w : Word s (k+1)) (t : Itinerary (k+1) (k+1)) (hw : 0 < walkProbability w t) (q : ℕ) :
    valid_error w t q := by
  obtain ⟨e,he,hb⟩ := off_diag h hs (by omega) (by omega) (by omega)
    (longer w) (detour t) (by rw [detour_prob];exact hw) q
  refine ⟨e,?_,hb.trans (detour_bound _ _)⟩
  simpa only [symmetrized,detour_prob,detour_visited,detour_order,coefficient,detour_prescribed] using he

theorem solution : Audit.A4292.claim_37 ↔ Audit.A4292s37.claim_1 := by
  constructor
  · intro h d hd he p hp k n hk hn _ w t ht q
    have h' : 0 < d/2 := by have := Nat.even_iff.mp he;omega
    have ok : 0 < walkProbability (other w) t := by
      obtain ⟨g,hg⟩ := ht
      exact (feasible_iff w t).mpr ⟨n,t,g,rfl,hg⟩
    simp only [sym_chance_eq,same_order,point_values h' hk p hp w t ht]
    simpa only [Nat.cast_add,Nat.cast_one] using h _ _ _ h' hn hk _ _ ok q
  · intro h s n k hs hn hk w t hw q
    by_cases e : k = n
    · subst n
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact diagonal h hs w t hw q
    · exact off_diag h hs hn hk e w t hw q

end Sub.S4447
