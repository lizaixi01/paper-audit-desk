import Audit.A4292
import Audit.A4292s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4439

open Audit.A4292.Friedman0405020WalkReadback
open Audit.A4292.Friedman0405020LateReadback (walkFeasible initialNaming evaluateExpansion coefficientHasSumEq17 polynomialExpansionCoefficients17 walkCollectionCoefficient dTreelike stslCollection stslCounts511 uniqueStslName511 firstCycle cycleCondition511)
open Audit.A4292s41 Finset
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

theorem other_irred (w : WordD d k) : irreducible (other w) ↔ reduced w := by
  unfold irreducible reduced
  have e (i j : Fin k) : other w j = (other w i).reverse ↔ w j = ((w i).1, !(w i).2) := by
    simp only [other,Letter.reverse]
    cases hj : w j with
    | mk t b =>
      cases hi : w i with
      | mk s a => cases b <;> cases a <;> simp
  exact ⟨fun h i j hij he => h i j hij.symm ((e i j).mpr he),
    fun h i j hij he => h i j hij.symm ((e i j).mp he)⟩

theorem naming_unique (t u : Visits k (k+1)) (ht : initialNaming t) (hu : initialNaming u)
    (e : shape t = shape u) : t = u := by
  have step (f g : Visits k (k+1)) (hs : initialNaming g) (eq : shape f = shape g)
      (i : Fin (k+1)) (ih : ∀ j, j < i → f j = g j) : g i ≤ f i := by
    by_contra! h
    obtain ⟨j,hj,he⟩ := hs i (f i) h
    have lt : j < i := hj.lt_of_ne (by intro z; subst j; exact h.ne' he)
    have w : f j = f i := (ih j lt).trans he
    have w' : g j = g i := (congrFun (congrFun eq j) i).mp w
    exact h.ne (he.symm.trans w')
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => exact le_antisymm (step u t ht e.symm i (fun j h => (ih j h).symm)) (step t u hu e i ih)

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

def letters (d k : ℕ) : WordD d k ≃ Word (d/2) k where
  toFun := other
  invFun w i := ((w i).1,!(w i).2)
  left_inv w := by funext i; simp [other]
  right_inv w := by funext i; simp [other]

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

def represents (W : Family d) (U : Collection (d/2)) : Prop :=
  ∀ k n : ℕ, 0 < k → ∀ (w : WordD d k) (t : Visits k n),
    W k w (shape t) ↔ (other w,t) ∈ U n k

theorem sum_by_order (p : PolySeq d) (W : Family d) (i r : ℕ) (hi : i < r) (w : WordD d k) :
    (∑ j ∈ range r, ∑ R : Shape k with W k w R ∧ orderW w R = j,
      if j ≤ i then atInputs p (i-j) w R else 0) =
    (∑ R : Shape k with W k w R ∧ 0 ≤ orderW w R ∧ orderW w R ≤ (i:ℤ),
      atInputs p (((i:ℤ)-orderW w R).toNat) w R) := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  by_cases h : W k w R ∧ 0 ≤ orderW w R ∧ orderW w R ≤ (i:ℤ)
  · rw [ite_eq_left h,sum_eq_single (orderW w R).toNat]
    · rw [ite_eq_left (show W k w R ∧ orderW w R = ((orderW w R).toNat:ℤ) from
        ⟨h.1,by omega⟩),ite_eq_left (by omega : (orderW w R).toNat ≤ i)]
      rw [show i-(orderW w R).toNat = ((i:ℤ)-orderW w R).toNat by omega]
    · intro a _ ha
      rw [ite_eq_right (by rintro ⟨_,hx⟩;omega)]
    · intro e
      exact (e (mem_range.mpr (by omega))).elim
  · rw [ite_eq_right h]
    refine sum_eq_zero fun j _ => ?_
    split
    · rename_i good
      exact ite_eq_right (by intro hx;exact h ⟨good.1,by omega,by omega⟩)
    · rfl

theorem single_word_term (p : PolySeq d) (hp : expands p) (hd : 0 < d/2) (hk : 0 < k)
    {W : Family d} {U : Collection (d/2)} (rep : represents W U) (hw : ssiic W)
    (i : ℕ) (w : WordD d k) :
    (∑ t : Visits k (k+1) with (other w,t) ∈ U (k+1) k ∧ initialNaming t ∧
        0 ≤ order (other w) t ∧ order (other w) t ≤ (i:ℤ),
      coefficient (other w) t (((i:ℤ)-order (other w) t).toNat)) =
    (∑ R : Shape k with W k w R ∧ 0 ≤ orderW w R ∧ orderW w R ≤ (i:ℤ),
      atInputs p (((i:ℤ)-orderW w R).toNat) w R) := by
  refine sum_bij (fun t _ => shape t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h,_,a,b⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,(rep _ _ hk w t).mpr h,by rw [same_order];exact ⟨a,b⟩⟩
  · intro a ha b hb he
    exact naming_unique a b (mem_filter.mp ha).2.2.1 (mem_filter.mp hb).2.2.1 he
  · intro R hR
    obtain ⟨h,lo,up⟩ := (mem_filter.mp hR).2
    obtain ⟨n,t,_,ht,_⟩ := (hw _ hk _ _ h).1
    obtain ⟨u,hu,he⟩ := first_naming t
    have z := he.trans ht
    rw [←z,same_order] at lo up
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,(rep _ _ hk w u).mp (by rw [z];exact h),hu,lo,up⟩,z⟩
  · intro t ht
    have yes := (rep _ _ hk w t).mpr (mem_filter.mp ht).2.1
    obtain ⟨n,u,g,e,f⟩ := (hw _ hk w _ yes).1
    have hu := (other_feasible w t).mpr (move_follows _ _ _ e g f)
    rw [same_order]
    exact (congrFun (value_identity hd hk p hp w t hu) _).symm

theorem term_eq (p : PolySeq d) (hp : expands p) (hd : 0 < d/2) (hk : 0 < k)
    {W : Family d} {U : Collection (d/2)} (rep : represents W U) (hw : ssiic W)
    (i r : ℕ) (hi : i < r) :
    term p W r i k = walkCollectionCoefficient U i k := by
  unfold term walkCollectionCoefficient
  rw [sum_comm,sum_filter,Fintype.sum_prod_type]
  refine Fintype.sum_equiv (letters d k) _ _ ?_
  intro w
  rw [sum_by_order _ _ _ _ hi]
  refine Eq.trans (single_word_term p hp hd hk rep hw i w).symm ?_
  rw [sum_filter]
  rfl


theorem end_reduced {s : ℕ} (w : Word s k) (t : Itinerary n k)
    (h : walkFeasible w t) (c : closedSTSL (w,t)) :
    ∀ i j, i.val = 0 → j.val+1 = k → w i ≠ (w j).reverse := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨hi,hc,hinj⟩ := c
  change irreducible w at hi
  change t 0 = t (Fin.last k) at hc
  change Function.Injective (fun i : Fin k => t i.castSucc) at hinj
  intro i j i0 jn bad
  have k2 : 2 ≤ k := by
    by_contra! h
    have e : i = j := Fin.ext (by omega)
    rw [e] at bad
    have a := congrArg Prod.snd bad
    simp [Letter.reverse] at a
  have s0 : i.castSucc = 0 := Fin.ext (by simpa using i0)
  have sn : j.succ = Fin.last k := Fin.ext (by simpa using jn)
  have en : t i.succ = t j.castSucc := by
    have a := hp i
    have b := hp j
    rw [bad] at a
    cases he : w j with
    | mk r b' =>
      cases b' <;> simp [source,target,bad,Letter.reverse,he,s0,sn,hc] at a b
      · exact (p r).injective (a.trans b.symm)
      · exact a.symm.trans b
  let l : Fin k := ⟨1,k2⟩
  have ee : l.castSucc = i.succ := Fin.ext (by simp [l,i0])
  have el : l = j := hinj (by change t l.castSucc = t j.castSucc; rwa [ee])
  have ad : j.val = i.val+1 := by rw [←el];simp [l,i0]
  apply hi _ _ ad
  rw [bad]
  simp [Letter.reverse]

theorem stsl_ok (d : ℕ) : ssiic (stsl d) :=
  fun _ _ _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem stsl_rep (d : ℕ) : represents (stsl d) (stslCollection (s:=d/2)) := by
  intro k n hk w t
  constructor
  · intro h
    obtain ⟨m,u,g,e,f⟩ := h.1
    have hw := (other_feasible w t).mpr (move_follows w u t e g f)
    have hc : closedSTSL (other w,t) :=
      ⟨(other_irred w).mpr h.2.1,h.2.2.1,fun i j => h.2.2.2 i j⟩
    exact ⟨hw,hc,end_reduced _ _ hw hc⟩
  · rintro ⟨h,⟨hr,hc,hi⟩,_⟩
    obtain ⟨g,hg⟩ := (other_feasible w t).mp h
    exact ⟨⟨n,t,g,rfl,hg⟩,(other_irred w).mp hr,hc,fun _ _ e => hi e⟩

theorem one_generator_coeff (hk : 0 < k) (w : Word 1 k) (h : cycleCondition511 w) (i : ℕ) :
    |coefficient w (firstCycle k) i| ≤ 1 := by
  have z := (stslCounts511 hk w h).2
  have eq : prescribed w (firstCycle k) 0 = visited (firstCycle k) := by
    simp [order,forced] at z
    omega
  rw [coefficient,Fin.prod_univ_one,eq,←prod_mul_distrib]
  have a (j : ℕ) : linearFactor j * (linearFactor j)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [linearFactor])
  simp_rw [a]
  simp only [prod_const_one,PowerSeries.coeff_one]
  split <;> norm_num

theorem one_gen_constant (w : Word 1 k) (h : irreducible w) (b : Fin k) (hb : b.val=0)
    (i : Fin k) : w i = w b := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
   induction i using Fin.induction with
   | zero =>
     have eq : (0 : Fin _) = b := Fin.ext (by simp [hb])
     rw [eq]
   | succ i ih =>
     have hx := h i.castSucc i.succ rfl
     refine Eq.trans ?_ ih
     exact Prod.ext (Subsingleton.elim _ _) (by
       by_contra hne
       apply hx
       apply Prod.ext (Subsingleton.elim _ _)
       simp only [Letter.reverse]
       cases e : (w i.castSucc).2 <;> cases e' : (w i.succ).2 <;> simp_all)

theorem small_case (i k : ℕ) (hk : 0 < k) :
    |walkCollectionCoefficient (stslCollection (s:=1)) i k| ≤ 2 := by
  let S := univ.filter (fun x : WalkPair 1 (k+1) k =>
      x ∈ stslCollection (k+1) k ∧ initialNaming x.2 ∧
      0 ≤ order x.1 x.2 ∧ order x.1 x.2 ≤ (i:ℤ))
  have props (x : WalkPair 1 (k+1) k) (hx : x ∈ S) :
      cycleCondition511 x.1 ∧ x.2 = firstCycle k := by
    obtain ⟨h,hn,_,_⟩ := (mem_filter.mp hx).2
    exact ⟨⟨h.2.1.1,h.2.2⟩,uniqueStslName511 hk hn h.2.1.2.1 h.2.1.2.2⟩
  let b : Fin k := ⟨0,hk⟩
  have hj : Set.InjOn (fun x : WalkPair 1 (k+1) k => (x.1 b).2) (S:Set _) := by
    intro x hx y hy hb
    refine Prod.ext (funext fun j => ?_) ((props _ hx).2.trans (props _ hy).2.symm)
    rw [one_gen_constant x.1 (props _ hx).1.1 b rfl j,one_gen_constant y.1 (props _ hy).1.1 b rfl j]
    exact Prod.ext (Subsingleton.elim _ _) hb
  have card : S.card ≤ 2 := by
    rw [←card_image_of_injOn hj]
    exact (card_le_univ _).trans_eq Fintype.card_bool
  unfold walkCollectionCoefficient
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=∑ _x ∈ S,(1:ℝ))
  · refine sum_le_sum fun x hx => ?_
    rw [(props _ hx).2]
    exact one_generator_coeff hk _ (props _ hx).1 _
  · simpa using (show (S.card:ℝ) ≤ 2 by exact_mod_cast card)

theorem gen_one_ram (i : ℕ) :
    ramanujan 2 (walkCollectionCoefficient (stslCollection (s:=1)) i) := by
  refine ⟨0,2,by norm_num,?_⟩
  intro k hk
  have a : (1:ℝ) ≤ k := by exact_mod_cast hk
  norm_num [Real.rpow_two]
  exact (small_case i k hk).trans (by nlinarith)

theorem ram_eq {d : ℕ} (hd : 2 ≤ d) {f g : ℕ → ℝ} (same : ∀ k, 0 < k → f k = g k) :
    dTreelike d f ↔ ramanujan d g := by
  have hv : 0 < (d:ℝ)-1 := by
    have z : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have root (k : ℕ) : Real.sqrt ((d:ℝ)-1)^k = ((d:ℝ)-1)^((k:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hv.le,show 1/2*(k:ℝ)=k/2 by ring]
  constructor
  · rintro ⟨_,P,C,hc,h⟩
    refine ⟨P,C,hc,?_⟩
    intro k hk
    have a := h k hk
    rwa [same k hk,root] at a
  · rintro ⟨P,C,hc,h⟩
    refine ⟨Real.sqrt_pos.mpr hv,P,C,hc,?_⟩
    intro k hk
    rw [same k hk,root]
    exact h k hk

theorem connect_term (hd : 0 < d/2) (p : PolySeq d) (hp : expands p) (i k : ℕ) (hk : 0 < k) :
    term p (stsl d) (i+1) i k = walkCollectionCoefficient (stslCollection (s:=d/2)) i k :=
  term_eq p hp hd hk (stsl_rep d) (stsl_ok d) i _ (by omega)

theorem solution : Audit.A4292.claim_41 ↔ Audit.A4292s41.claim_1 := by
  constructor
  · intro h d hd he p hp i
    have e : 2*(d/2) = d := by have := Nat.even_iff.mp he;omega
    have hd' : 0 < d/2 := by omega
    have aux (s : ℕ) (hs : 0 < s) :
        dTreelike (2*s) (walkCollectionCoefficient (stslCollection (s:=s)) i) := by
      by_cases hl : 2 ≤ s
      · exact h s hl i
      · have heq : s = 1 := by omega
        subst s
        exact (ram_eq (by decide : 2 ≤ 2) (fun _ _ => rfl)).mpr (gen_one_ram i)
    have a := aux (d/2) hd'
    rw [e] at a
    exact (ram_eq (by omega : 2 ≤ d) (fun k hk => (connect_term hd' p hp i k hk).symm)).mp a
  · intro h s hs i
    have bound : 0 < 2*s/2 := by omega
    obtain ⟨p,hp⟩ := get_expansion (d:=2*s) bound
    have r := (ram_eq (by omega : 2 ≤ 2*s) (fun k hk =>
      (connect_term bound p hp i k hk).symm)).mpr (h _ (by omega) (even_two_mul _) p hp i)
    rwa [show 2*s/2=s by omega] at r

end Sub.S4439
