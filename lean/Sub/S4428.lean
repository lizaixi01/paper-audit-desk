import Audit.A4292
import Audit.A4292s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4428

open Audit.A4292.Friedman0405020WalkReadback
open Audit.A4292.Friedman0405020LateReadback (walkFeasible initialNaming evaluateExpansion coefficientHasSumEq17 polynomialExpansionCoefficients17 isSSIIC walkCollectionCoefficient)
open Audit.A4292s40 Finset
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

theorem same_after (t : Visits k n) (p : Fin n → Fin m) (hp : Function.Injective p) :
    shape (p ∘ t) = shape t := by
  funext i j
  exact propext hp.eq_iff

theorem make_family (U : Collection (d/2)) (hu : isSSIIC U) :
    ∃ W : Family d, ssiic W ∧ represents W U := by
  let W : Family d := fun k w R => ∃ n : ℕ, ∃ t : Visits k n,
    shape t = R ∧ (other w,t) ∈ U n k
  have same {k n : ℕ} (w : WordD d k) (t u : Visits k n) (e : shape t = shape u)
      (ht : (other w,t) ∈ U n k) : (other w,u) ∈ U n k := by
    obtain ⟨p,hp⟩ := extend_matching t u (fun i j => Iff.of_eq (congrFun (congrFun e i) j))
    have a := hu.2.1 n k _ p ht
    rw [show p ∘ t = u from funext hp] at a
    exact a
  refine ⟨W,?_,?_⟩
  · rintro k _ w _ ⟨n,t,rfl,h⟩
    have g := hu.2.2.2 n k (other w,t) h
    exact ⟨(feasible_iff w t).mp (hu.1 n k (other w,t) h),(other_irred w).mp g.1,g.2⟩
  · intro k n _ w t
    refine ⟨?_,fun h => ⟨n,t,rfl,h⟩⟩
    rintro ⟨m,u,e,hu'⟩
    have pos : 0 < walkProbability (other w) u := hu.1 m k (other w,u) hu'
    rcases le_total m n with h|h
    · have p := (hu.2.2.1 m n k h (other w,u) pos).mp hu'
      exact same w _ t ((same_after _ _ (Fin.castLE_injective h)).trans e) p
    · have posT := (feasible_iff w t).mpr (e ▸ (feasible_iff w u).mp pos)
      apply (hu.2.2.1 n m k h (other w,t) posT).mpr
      exact same w u _ (e.trans (same_after _ _ (Fin.castLE_injective h)).symm) hu'

theorem make_collection (W : Family d) (hw : ssiic W) :
    ∃ U : Collection (d/2), isSSIIC U ∧ represents W U := by
  let U : Collection (d/2) := fun _ k => {x | 0 < k ∧ W k ((letters d k).symm x.1) (shape x.2)}
  have matchU (k n : ℕ) (w : WordD d k) (t : Visits k n) :
      (other w,t) ∈ U n k ↔ 0 < k ∧ W k w (shape t) := by
    change 0 < k ∧ W k ((letters d k).symm (letters d k w)) _ ↔ _
    rw [Equiv.symm_apply_apply]
  refine ⟨U,⟨?_,?_,?_,?_⟩,fun k n hk w t => by simp [matchU,hk]⟩
  · rintro n k ⟨z,t⟩ ht
    obtain ⟨w,rfl⟩ := (letters d k).surjective z
    have p := (matchU k n w t).mp ht
    exact (feasible_iff w t).mpr (hw k p.1 w _ p.2).1
  · rintro n k ⟨z,t⟩ p ht
    exact ⟨ht.1,by simpa only [same_after _ _ p.injective] using ht.2⟩
  · rintro n m k h ⟨z,t⟩ _
    simp only [U,Set.mem_ofPred_eq,same_after _ _ (Fin.castLE_injective h)]
  · rintro n k ⟨z,t⟩ ht
    obtain ⟨w,rfl⟩ := (letters d k).surjective z
    have p := (matchU k n w t).mp ht
    have h := hw k p.1 w _ p.2
    exact ⟨(other_irred _).mpr h.2.1,h.2.2⟩

theorem sums_equal {W : Family d} {U : Collection (d/2)} (rep : represents W U)
    (hk : 0 < k) (n : ℕ) :
    walkSum W k n = loopSum (fun x => x ∈ U n k) := by
  unfold walkSum loopSum
  rw [sum_filter,Fintype.sum_prod_type]
  refine Fintype.sum_equiv (letters d k) _ _ ?_
  intro w
  rw [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [rep k n hk w t,same_prob,letters,Equiv.coe_fn_mk]
  split <;> simp_all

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

theorem expansion_equal (p : PolySeq d) (hp : expands p) (hd : 0 < d/2) (hk : 0 < k)
    {W : Family d} {U : Collection (d/2)} (rep : represents W U) (hw : ssiic W)
    (r n : ℕ) :
    (∑ i ∈ range r, term p W r i k / (n:ℝ)^i) =
      ∑ i : Fin r, walkCollectionCoefficient U i.val k / (n:ℝ)^i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => walkCollectionCoefficient U i k / (n:ℝ)^i)]
  exact sum_congr rfl fun i hi => by rw [term_eq p hp hd hk rep hw i r (mem_range.mp hi)]

theorem write_error (x y b a : ℝ) (ha : 0 < a) :
    |x-y| ≤ b/a ↔ ∃ e : ℝ, x = y + e/a ∧ |e| ≤ b := by
  rw [le_div_iff₀ ha]
  constructor
  · intro h
    exact ⟨(x-y)*a,by rw [mul_div_cancel_right₀ _ ha.ne']; ring,
      by rw [abs_mul,abs_of_pos ha]; exact h⟩
  · rintro ⟨e,rfl,h⟩
    rwa [add_sub_cancel_left,abs_div,abs_of_pos ha,div_mul_cancel₀ _ ha.ne']

def estimate (r : ℕ) (C : ℝ) (s : ℕ) : Prop :=
  ∀ U : Collection s, isSSIIC U →
    ∀ n k : ℕ, 0 < n → 0 < k → k ≤ n/2 →
      |loopSum (fun x => x ∈ U n k) -
        (∑ i : Fin r, walkCollectionCoefficient U i.val k/(n:ℝ)^i.val)| ≤
        C*(k:ℝ)^(4*r)*((2*s:ℝ)-1)^k/(n:ℝ)^r

theorem solution : Audit.A4292.claim_40 ↔ Audit.A4292s40.claim_1 := by
  constructor
  · intro h r hr
    obtain ⟨C,hC,site⟩ := h r hr
    refine ⟨C,hC,?_⟩
    intro d hd he p hp W hw k n hk hn
    have e : 2*(d/2) = d := by have := Nat.even_iff.mp he;omega
    have ee : (2:ℝ)*(↑(d/2:ℕ)) = d := by exact_mod_cast e
    have hd' : 0 < d/2 := by omega
    obtain ⟨U,hu,rep⟩ := make_collection W hw
    have hn0 : 0 < n := by omega
    rw [←write_error _ _ _ _ (by positivity),
      sums_equal rep hk,expansion_equal p hp hd' hk rep hw]
    have hq := site _ hd' U hu n k (by omega) hk (by omega)
    rwa [ee] at hq
  · intro h r hr
    obtain ⟨C,hC,site⟩ := h r hr
    refine ⟨C,hC,?_⟩
    have aux (d : ℕ) (hd : 0 < d) (he : Even d) : estimate r C (d/2) := by
      have e : 2*(d/2) = d := by have := Nat.even_iff.mp he;omega
      have ee : (2:ℝ)*(↑(d/2:ℕ)) = d := by exact_mod_cast e
      have hd' : 0 < d/2 := by omega
      obtain ⟨p,hp⟩ := get_expansion hd'
      intro U hu n k hn hk hkn
      obtain ⟨W,hw,rep⟩ := make_family (d:=d) U hu
      rw [←sums_equal rep hk,←expansion_equal p hp hd' hk rep hw,ee,write_error _ _ _ _ (by positivity)]
      exact site d hd he p hp W hw k n hk (by omega)
    intro s hs
    have a := aux (2*s) (by omega) (even_two_mul s)
    rwa [show 2*s/2=s by omega] at a

end Sub.S4428
