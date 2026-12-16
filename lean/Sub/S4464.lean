import Audit.A4292
import Audit.A4292s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4464

open Audit.A4292.Friedman0405020WalkReadback
open Audit.A4292.Friedman0405020LateReadback (walkFeasible initialNaming coefficientHasSumEq17 walkCollectionCoefficient irreducibleClosedCollection gCoefficient dTreelike dTreePrincipal)
open Audit.A4292s12 Finset Filter
open scoped Classical Topology

abbrev SymDraw (d n : ℕ) := Draw n d
abbrev Visits (k n : ℕ) := Fin (k+1) → Fin n
abbrev Shape (k : ℕ) := Fin (k+1) → Fin (k+1) → Prop

variable {d k n m : ℕ}

def shape (t : Visits k n) : Shape k := fun i j => t i = t j
def entry (w : WordD d k) (i : Fin k) := if (w i).2 then i.castSucc else i.succ
def exitPos (w : WordD d k) (i : Fin k) := if (w i).2 then i.succ else i.castSucc
def follows (w : WordD d k) (t : Visits k n) (g : SymDraw d n) : Prop :=
  ∀ i, g (w i).1 (t (entry w i)) = t (exitPos w i)

noncomputable def chance (w : WordD d k) (t : Visits k n) : ℝ :=
  ((univ.filter (follows w t)).card : ℝ) / Fintype.card (SymDraw d n)

def possible (w : WordD d k) (R : Shape k) :=
  ∃ n : ℕ, ∃ (t : Visits k n) (g : SymDraw d n), shape t = R ∧ follows w t g

noncomputable def vertices (R : Shape k) := Nat.card (Set.range R)

noncomputable def symChance (w : WordD d k) (R : Shape k) (m : ℕ) : ℝ :=
  ∑ t : Visits k m with shape t = R, chance w t

def reduced (w : WordD d k) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → w j ≠ ((w i).1, !(w i).2)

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
  simp [SymDraw,Draw,Fintype.card_perm,A]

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

def Fresh (t : Visits k n) (i : Fin (k+1)) := ∀ j, t j = t i → i ≤ j

theorem earliest (t : Visits k n) (x : Fin n) (hx : x ∈ univ.image t) :
    ∃ i, Fresh t i ∧ t i = x := by
  let S := univ.filter fun i => t i = x
  obtain ⟨i,_,hi⟩ := mem_image.mp hx
  have h : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have z := (mem_filter.mp (S.min'_mem h)).2
  exact ⟨_,fun j hj => S.min'_le j (mem_filter.mpr ⟨mem_univ _,hj.trans z⟩),z⟩

variable {s : ℕ}

def stamp (w : Word s k) (t : Itinerary n k) (i : Fin k) :
    Σ _ : Fin s, Fin n := ⟨(w i).1,source w t i⟩

theorem stamps_bound (w : Word s k) (t : Itinerary n k) (S : Finset (Fin k))
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → stamp w t i ≠ stamp w t j) :
    S.card ≤ forced w t := by
  let E : Finset (Σ _ : Fin s, Fin n) := univ.sigma fun j =>
    (stepPositions w j).image (source w t)
  have e : E.card = forced w t := card_sigma _ _
  rw [←e]
  apply card_le_card_of_injOn (stamp w t)
  · intro i _
    exact mem_sigma.mpr ⟨mem_univ _,mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  · intro i hi j hj he
    rcases lt_trichotomy i j with l|l|l
    · exact (h i hi j hj l he).elim
    · exact l
    · exact (h j hj i hi l he.symm).elim

theorem stamp_pair (w : Word s k) (t : Itinerary n k) (ht : walkFeasible w t)
    (i j : Fin k) (he : stamp w t i = stamp w t j) :
    (w j = w i ∧ t i.castSucc = t j.castSucc ∧ t i.succ = t j.succ) ∨
    (w j = (w i).reverse ∧ t i.castSucc = t j.succ ∧ t i.succ = t j.castSucc) := by
  have h1 : (w i).1 = (w j).1 := congrArg Sigma.fst he
  have h2 : source w t i = source w t j := congrArg (fun z => z.2) he
  obtain ⟨p,hp⟩ := ht
  have h3 : target w t i = target w t j := by rw [←hp,←hp,h1,h2]
  cases h4 : (w i).2 <;> cases h5 : (w j).2 <;>
    simp [source,target,h4,h5] at h2 h3 <;>
    simp [Prod.ext_iff,h1,h4,h5,Letter.reverse,h2,h3]

theorem first_enter (w : Word s k) (t : Itinerary n k) (ht : walkFeasible w t) :
    -1 ≤ order w t := by
  let A := univ.filter fun i : Fin k => Fresh t i.succ
  have a : A.card ≤ forced w t := by
    apply stamps_bound
    intro i _ j hj hij he
    have hj' := (mem_filter.mp hj).2
    rcases stamp_pair w t ht i j he with ⟨_,_,eq⟩|⟨_,eq,_⟩
    · have := hj' i.succ eq; simp only [Fin.le_def,Fin.val_succ] at this;omega
    · have := hj' i.castSucc eq; simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc] at this;omega
  have b : univ.image t ⊆ insert (t 0) (A.image fun i => t i.succ) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := earliest t x hx
    by_cases h : i = 0
    · exact mem_insert.mpr (.inl (by rw [h]))
    · obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr h
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩))
  have c := (card_le_card b).trans (card_insert_le _ _)
  have e : visited t ≤ A.card+1 := c.trans (Nat.add_le_add_right card_image_le _)
  unfold order
  omega

theorem first_leave (w : Word s k) (t : Itinerary n k) (ht : walkFeasible w t)
    (hr : irreducible w) (hc : t 0 = t (Fin.last k)) (hk : 0 < k) : 0 ≤ order w t := by
  let A := univ.filter fun i : Fin k => Fresh t i.castSucc
  have a : A.card ≤ forced w t := by
    apply stamps_bound
    intro i _ j hj hij he
    have hj' := (mem_filter.mp hj).2
    rcases stamp_pair w t ht i j he with ⟨_,eq,_⟩|⟨hx,_,eq⟩
    · have := hj' i.castSucc eq; simp only [Fin.le_def,Fin.val_castSucc] at this;omega
    · have := hj' i.succ eq; simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc] at this
      exact hr i j (by omega) hx
  have b : univ.image t ⊆ A.image fun i => t i.castSucc := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := earliest t x hx
    have h : i ≠ Fin.last k := by
      rintro rfl
      have := hi 0 hc; simp only [Fin.le_def,Fin.val_last,Fin.val_zero] at this
      omega
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last h
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have e : visited t ≤ A.card := (card_le_card b).trans card_image_le
  unfold order
  omega

def advance (g : Draw n d) (v : Fin n) (a : Fin (d/2) × Bool) :=
  if a.2 then g a.1 v else (g a.1).symm v

theorem follows_steps (w : WordD d k) (t : Visits k n) (g : Draw n d) :
    follows w t g ↔ ∀ i, t i.succ = advance g (t i.castSucc) (w i) := by
  apply forall_congr'
  intro i
  cases e : (w i).2 <;> simp [entry,exitPos,advance,e,Equiv.eq_symm_apply,eq_comm]

theorem path_lemma (w : WordD d k) (g : Draw n d) (v : Fin n) :
    ∃ t : Visits k n, follows w t g ∧ t 0 = v ∧ t (Fin.last k) = runW g w v ∧
      ∀ u, follows w u g → u 0 = v → u = t := by
  induction k generalizing v with
  | zero =>
    refine ⟨fun _ => v,fun i => Fin.elim0 i,rfl,by simp [runW],?_⟩
    intro u _ hu
    funext i
    exact (congrArg u (show i = 0 by omega)).trans hu
  | succ k ih =>
    obtain ⟨t,ht,hz,hl,huniq⟩ := ih (fun i => w i.succ) (advance g v (w 0))
    refine ⟨Fin.cons v t,?_,by simp,?_,?_⟩
    · rw [follows_steps]
      intro i
      cases i using Fin.cases with
      | zero => simpa using hz
      | succ i => simpa [Fin.castSucc_succ] using (follows_steps _ _ _).mp ht i
    · rw [show Fin.last (k+1) = (Fin.last k).succ from rfl,Fin.cons_succ,hl]
      simp [runW,List.ofFn_succ,advance]
    · intro u hu h0
      rw [follows_steps] at hu
      have e : (fun i : Fin (k+1) => u i.succ) = t := by
        apply huniq
        · rw [follows_steps]
          intro i
          simpa [Fin.castSucc_succ] using hu i.succ
        · simpa [h0] using hu 0
      funext i
      cases i using Fin.cases with
      | zero => simpa using h0
      | succ i => simpa using congrFun e i

theorem fix_same (w : WordD d k) (u v : Fin n) : fixChance w n u = fixChance w n v := by
  let p := Equiv.swap u v
  let e : Draw n d ≃ Draw n d := Equiv.piCongrRight fun _ => (MulAut.conj p).toEquiv
  have step (g : Draw n d) (x : Fin n) (a : Fin (d/2) × Bool) :
      advance (e g) (p x) a = p (advance g x a) := by
    have eq : e g a.1 = p * g a.1 * p⁻¹ := rfl
    unfold advance
    rw [eq]
    cases a.2 <;> simp [←Equiv.Perm.inv_def] <;> exact p.symm_apply_apply x
  have fold (g : Draw n d) (l : List (Fin (d/2) × Bool)) (x : Fin n) :
      l.foldl (advance (e g)) (p x) = p (l.foldl (advance g) x) := by
    induction l generalizing x with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons,step,ih,List.foldl_cons]
  have valid (g : Draw n d) : runW g w u = u ↔ runW (e g) w v = v := by
    rw [←show p u = v from Equiv.swap_apply_left u v]
    change _ ↔ (List.ofFn w).foldl (advance (e g)) (p u) = p u
    rw [fold,p.injective.eq_iff]
    rfl
  have bij : {g // runW g w u = u} ≃ {g // runW g w v = v} := e.subtypeEquiv valid
  have eq := Fintype.card_congr bij
  simp only [Fintype.card_subtype] at eq
  unfold fixChance proportion
  congr 2
  convert eq using 3

def loopOK (w : WordD d k) (t : Visits k n) :=
  possible w (shape t) ∧ t 0 = t (Fin.last _)

noncomputable def pathSum (w : WordD d k) (n : ℕ) :=
  ∑ t : Visits k n with loopOK w t, chance w t

theorem path_total (w : WordD d k) (n : ℕ) :
    pathSum w n = ∑ v : Fin n, fixChance w n v := by
  have ct (g : Draw n d) :
      ((univ.filter (loopOK w)).filter fun t : Visits k n => follows w t g).card =
        (univ.filter fun v : Fin n => runW g w v = v).card := by
    refine card_bij (fun t _ => t 0) ?_ ?_ ?_
    · intro t ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      obtain ⟨u,_,_,hu,huniq⟩ := path_lemma w g (t 0)
      have h := huniq t hb rfl
      exact mem_filter.mpr ⟨mem_univ _,hu.symm.trans
        ((congrFun h.symm _).trans (mem_filter.mp ha).2.2.symm)⟩
    · intro t ht u hu h
      obtain ⟨a,_,_,_,uniq⟩ := path_lemma w g (u 0)
      exact (uniq t (mem_filter.mp ht).2 h).trans (uniq u (mem_filter.mp hu).2 rfl).symm
    · intro v hv
      obtain ⟨t,hf,h0,hl,_⟩ := path_lemma w g v
      exact ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨n,t,g,rfl,hf⟩,
        h0.trans (hl.trans (mem_filter.mp hv).2).symm⟩,hf⟩,h0⟩
  unfold pathSum chance fixChance proportion
  rw [←sum_div,←sum_div,card_univ]
  congr 1
  simp only [←sum_boole]
  rw [sum_comm,sum_comm (s:=univ (α:=Fin n))]
  apply sum_congr rfl
  intro g _
  have ch := congrArg (Nat.cast : ℕ → ℝ) (ct g)
  simp only [←sum_boole] at ch
  refine ch.trans ?_
  exact sum_congr rfl fun _ _ => by congr 1

theorem path_avg (w : WordD d k) (v : Fin n) :
    pathSum w n / (n:ℝ) = fixChance w n v := by
  have h : n ≠ 0 := by have := v.isLt;omega
  rw [path_total,sum_congr rfl (g:=fun _ => fixChance w n v) (fun x _ => fix_same w x v),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

noncomputable def reps (w : WordD d k) :=
  univ.filter fun t : Visits k (k+1) => loopOK w t ∧ initialNaming t

theorem loop_ext (w : WordD d k) (t : Visits k n) (u : Visits k m) (h : shape t = shape u) :
    loopOK w t ↔ loopOK w u := by
  unfold loopOK
  exact and_congr (by rw [h]) (Iff.of_eq (congrFun (congrFun h 0) (Fin.last k)))

theorem loop_feasible (w : WordD d k) (t : Visits k n) (h : loopOK w t) :
    walkFeasible (other w) t := by
  obtain ⟨m,u,g,e,hg⟩ := h.1
  exact (other_feasible w t).mpr (move_follows _ _ _ e g hg)

theorem path_group (w : WordD d k) (n : ℕ) :
    pathSum w n = ∑ t ∈ reps w, symChance w (shape t) n := by
  let S := univ.filter (fun t : Visits k n => loopOK w t)
  have h (u) (hu : u ∈ S) : shape u ∈ (reps w).image shape := by
    obtain ⟨t,h1,h2⟩ := first_naming u
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,
      (loop_ext _ _ _ h2).mpr (mem_filter.mp hu).2,h1⟩,h2⟩
  unfold pathSum
  rw [←sum_fiberwise_of_maps_to h (chance w)]
  rw [sum_image]
  · refine sum_congr rfl fun t ht => ?_
    unfold symChance
    congr 1
    ext u
    simp only [S,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun e => (loop_ext _ _ _ e).mpr (mem_filter.mp ht).2.1
  · exact fun t ht u hu => naming_unique t u (mem_filter.mp ht).2.2 (mem_filter.mp hu).2.2

noncomputable def offset (w : WordD d k) (t : Visits k (k+1)) :=
  (order (other w) t + 1).toNat

noncomputable def series (w : WordD d k) (t : Visits k (k+1)) (i : ℕ) :=
  if offset w t ≤ i then coefficient (other w) t (i-offset w t) else 0

theorem offset_eq (w : WordD d k) (t : Visits k (k+1)) (ht : t ∈ reps w) :
    (offset w t : ℤ) = order (other w) t + 1 := by
  have := first_enter _ _ (loop_feasible w t (mem_filter.mp ht).2.1)
  unfold offset
  omega

theorem shifted (w : WordD d k) (t : Visits k (k+1)) (ht : t ∈ reps w)
    (hd : 0 < d/2) (hk : 0 < k) (hn : k+1 ≤ n) :
    HasSum (fun i => series w t i / (n:ℝ)^i) (symChance w (shape t) n / (n:ℝ)) := by
  have fn := coefficientHasSumEq17 hd hk hn (other w) t (loop_feasible w t (mem_filter.mp ht).2.1)
  rw [←lifted_eq] at fn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : (n:ℝ)^(offset w t) = (n:ℝ)^(order (other w) t)*(n:ℝ) := by
    rw [←zpow_natCast,offset_eq w t ht,zpow_add₀ hp.ne',zpow_one]
  have z := fn.div_const ((n:ℝ)^(offset w t))
  have he : symChance w (shape t) n * (n:ℝ)^(order (other w) t) / (n:ℝ)^offset w t =
      symChance w (shape t) n / (n:ℝ) := by
    rw [e];field_simp
  rw [he] at z
  apply (hasSum_nat_add_iff' (offset w t)).mp
  rw [sum_eq_zero (fun i hi => by simp [series,not_le.mpr (mem_range.mp hi)]),sub_zero]
  apply z.congr_fun
  intro i
  simp [series,pow_add,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

noncomputable def canonical (d : ℕ) : Coefs d :=
  fun k w i => if k = 0 then (if i = 0 then 1 else 0) else ∑ t ∈ reps w, series w t i

theorem canonical_expands (hd : 0 < d/2) : expansion (canonical d) := by
  intro k w
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  intro v
  by_cases hk : k = 0
  · subst k
    have eq : fixChance w n v = 1 := by
      have h : Nonempty (Draw n d) := ⟨fun _ => 1⟩
      simp [fixChance,runW,proportion,div_self]
    rw [eq]
    apply (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun
    intro i
    by_cases hi : i = 0 <;> simp [canonical,hi]
  · rw [←path_avg w v,path_group w n,sum_div]
    have z := hasSum_sum (s:=reps w) (fun t ht => shifted w t ht hd (Nat.pos_of_ne_zero hk) hn)
    simpa only [canonical,ite_eq_right hk,sum_div] using z

theorem all_coefs (a : Coefs d) (ha : expansion a) (hd : 0 < d/2) : a = canonical d := by
  funext k w
  apply power_unique _ _ (fun n => pathSum w n / (n:ℝ))
  · filter_upwards [ha k w,eventually_gt_atTop 0] with n hn hn'
    rw [path_avg w (⟨0,hn'⟩ : Fin n)]
    exact hn _
  · filter_upwards [canonical_expands hd k w,eventually_gt_atTop 0] with n hn hn'
    rw [path_avg w (⟨0,hn'⟩ : Fin n)]
    exact hn _

theorem rep_iff (w : WordD d k) (t : Visits k (k+1)) (hk : 0 < k) :
    (w ∈ reducedWords d k ∧ t ∈ reps w) ↔
    ((other w,t) ∈ irreducibleClosedCollection (k+1) k ∧ initialNaming t ∧ 0 ≤ order (other w) t) := by
  have hr : w ∈ reducedWords d k ↔ irreducible (other w) := by
    rw [other_irred]
    exact mem_filter.trans (and_iff_right (mem_univ _))
  rw [hr]
  constructor
  · rintro ⟨r,ht⟩
    obtain ⟨hl,hi⟩ := (mem_filter.mp ht).2
    have hf := loop_feasible w t hl
    exact ⟨⟨hf,r,hl.2⟩,hi,first_leave _ _ hf r hl.2 hk⟩
  · rintro ⟨⟨hf,r,hc⟩,hi,_⟩
    obtain ⟨g,hg⟩ := (other_feasible w t).mp hf
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,⟨⟨k+1,t,g,rfl,hg⟩,hc⟩,hi⟩⟩

theorem sum_all {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, f x = ∑ x, if x ∈ s then f x else 0 := by
  rw [←sum_filter]
  simp

theorem sum_mask {α : Type} [Fintype α] (h : Prop) [Decidable h] (f : α → ℝ) :
    (if h then ∑ x, f x else 0) = ∑ x, if h then f x else 0 := by
  by_cases a : h <;> simp [a]

theorem g_match (a : Coefs d) (ha : expansion a) (hd : 0 < d/2) (hk : 0 < k) (i : ℕ) :
    gCoeff a i k = gCoefficient (d/2) i k := by
  rw [all_coefs a ha hd]
  unfold gCoeff gCoefficient walkCollectionCoefficient
  simp only [canonical,ite_eq_right hk.ne']
  rw [sum_all (reducedWords d k),sum_filter,Fintype.sum_prod_type]
  apply Fintype.sum_equiv (letters d k)
  intro w
  rw [sum_all (reps w),sum_mask]
  apply sum_congr rfl
  intro t _
  change (if w ∈ reducedWords d k then if t ∈ reps w then series w t (i+1) else 0 else 0) =
    if (other w,t) ∈ irreducibleClosedCollection (k+1) k ∧ initialNaming t ∧
      0 ≤ order (other w) t ∧ order (other w) t ≤ (i:ℤ)
    then coefficient (other w) t (((i:ℤ)-order (other w) t).toNat) else 0
  rw [←ite_and]
  by_cases h : w ∈ reducedWords d k ∧ t ∈ reps w
  · obtain ⟨b,c,e⟩ := (rep_iff w t hk).mp h
    have eq := offset_eq w t h.2
    have hf : offset w t ≤ i+1 ↔ order (other w) t ≤ (i:ℤ) := by omega
    have hg : i+1-offset w t = ((i:ℤ)-order (other w) t).toNat := by omega
    simp only [series,hf,hg,b,c,e,true_and,h,ite_true]
  · have hn : ¬ ((other w,t) ∈ irreducibleClosedCollection (k+1) k ∧ initialNaming t ∧
        0 ≤ order (other w) t ∧ order (other w) t ≤ (i:ℤ)) :=
      fun a => h ((rep_iff w t hk).mpr ⟨a.1,a.2.1,a.2.2.1⟩)
    simp only [ite_eq_right h,ite_eq_right hn]

theorem main_eq (hd : 3 ≤ d) (_he : Even d) (a : Coefs d) (ha : expansion a)
    (i : ℕ) (p : Polynomial ℝ) :
    leading d (gCoeff a i) p ↔ dTreePrincipal d (gCoefficient (d/2) i) p := by
  have hz : 0 < d/2 := by omega
  have h : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have e (k : ℕ) : ((d:ℝ)-1)^((k:ℝ)/2) = Real.sqrt ((d:ℝ)-1)^k := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by linarith : (0:ℝ) ≤ d - 1)]
    ring_nf
  unfold leading dTreePrincipal Audit.A4292.Friedman0405020PolynomialReadback.ramanujanPrincipalWitness
  refine exists_congr fun c => and_congr_right fun _ => forall_congr' fun k =>
    imp_congr_right fun hk => ?_
  rw [g_match a ha hz hk,e]

theorem tree_eq (hd : 3 ≤ d) (he : Even d) (a : Coefs d) (ha : expansion a)
    (i : ℕ) : (∃ p, leading d (gCoeff a i) p) ↔ dTreelike d (gCoefficient (d/2) i) := by
  have h : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hz : 0 < Real.sqrt ((d:ℝ)-1) := Real.sqrt_pos.mpr (by linarith)
  unfold dTreelike Audit.A4292.Friedman0405020PolynomialReadback.ramanujanOrder
  rw [and_iff_right hz]
  exact exists_congr (main_eq hd he a ha i)

theorem doubled (he : Even d) : 2*(d/2) = d := by
  have := Nat.even_iff.mp he;omega

open Audit.A4292.Friedman0405020LateReadback (rootEdge spectralMoment sortedSpectrum adjacency outgoing)
open Audit.A4292.Friedman0405020TangleReadback (permutationGraph PairedGraph)
theorem perm_cell {n d : ℕ} (g : Fin (d/2) → Equiv.Perm (Fin n)) (u w : Fin n) : adjacency (permutationGraph g) u w =
    ∑ j, ((if g j u = w then 1 else 0) + if g j w = u then 1 else 0 : ℝ) := by
  let H := permutationGraph g
  have goal : adjacency H u w = ((↑((univ.filter fun e =>
      H.source e = u ∧ H.target e = w).card)) : ℝ) := by
    unfold adjacency
    congr 2
    ext e
    simp only [outgoing,mem_filter,mem_univ,true_and]
  rw [sum_add_distrib]
  rw [goal,← sum_boole]
  rw [Fintype.sum_prod_type]
  simp only [H,Fintype.sum_bool,PairedGraph.target,permutationGraph,Bool.not_true,
    Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,add_comm]
  have inner (u w : Fin n) (j : Fin (d/2)) :
      (∑ x : Fin n, if x = u ∧ g j x = w then (1 : ℝ) else 0) =
        if g j u = w then 1 else 0 := by simp [ite_and]
  congr 1
  · exact sum_congr rfl (fun j _ => inner u w j)
  · refine sum_congr rfl (fun j _ => ?_)
    simp_rw [and_comm]
    exact inner w u j


theorem eig_eq (g : Draw n d) (i : Fin n) : eig g i = sortedSpectrum (permutationGraph g) i := by
  have e : mat g = adjacency (permutationGraph g) := by
    ext u v
    rw [perm_cell (d:=d)]
    simp [mat,occurrence,sum_add_distrib]
  unfold eig sortedSpectrum
  congr 2

theorem moment_eq (d n k : ℕ) :
    (∑ g : Draw n d, ∑ i : Fin n, if i.val = 0 then 0 else (eig g i)^k) /
          (Fintype.card (Draw n d):ℝ) = spectralMoment (d/2) n k := by
  unfold spectralMoment
  congr 1
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro i _
  rw [eig_eq]
  by_cases h : i.val = 0
  · simp [h]
  · simp [h,Nat.pos_of_ne_zero h]

def moment_flag (d s : ℕ) (r : ℕ) :=
  ∃ C : ℝ, ∀ n k : ℕ, 0 < n → 0 < k →
    (k : ℝ) ≤ (r+1 : ℝ)*Real.log n/Real.log ((d : ℝ)/rootEdge d) →
      spectralMoment s n k ≤ (rootEdge d * ((d : ℝ)/rootEdge d)^(1/(r+1 : ℝ)) *
        (1+C*Real.log (Real.log n)/Real.log n))^k

theorem moment_iff (d r : ℕ) :
    (∃ c : ℝ, ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
      let b := 2 * Real.sqrt ((d:ℝ)-1)
      let h := ((r:ℝ)+1) * Real.log n / Real.log ((d:ℝ) / b)
      let ρ := b * ((d:ℝ)/b)^(1/((r:ℝ)+1)) *
        (1 + c * Real.log (Real.log n) / Real.log n)
      (k:ℝ) ≤ h →
        (∑ g : Draw n d, ∑ i : Fin n, if i.val = 0 then 0 else (eig g i)^k) /
          (Fintype.card (Draw n d):ℝ) ≤ ρ^k) ↔ moment_flag d (d/2) r := by
  unfold moment_flag rootEdge
  simp only [moment_eq]
  apply exists_congr
  intro c
  constructor
  · intro h n k hn hk z
    have hn' : 2 ≤ n := by
      by_contra! e
      have : n = 1 := by omega
      simp [this] at z
      omega
    exact h n k hn' hk z
  · intro h n k hn hk
    exact h n k (by omega) hk

theorem solution : Audit.A4292.claim_12 ↔ Audit.A4292s12.claim_1 := by
  constructor
  · intro h d r hd he hr a ha hi
    have hs : 2 ≤ d/2 := by have := doubled he;omega
    apply (moment_iff d r).mpr
    have h0 (i) (l : i ≤ r) := (tree_eq hd he a ha i).mp (hi i l)
    have key : (∀ i ≤ r, dTreelike (2*(d/2)) (gCoefficient (d/2) i)) →
        moment_flag (2*(d/2)) (d/2) r := by
      unfold moment_flag
      push_cast
      exact h _ r hs (by rw [doubled he];exact hr)
    rw [doubled he] at key
    exact key h0
  · intro h s r hs hr ht
    have hd : 3 ≤ 2*s := by omega
    have ha := canonical_expands (d:=2*s) (by omega)
    have tt (i) (hi : i ≤ r) : ∃ p, leading (2*s) (gCoeff (canonical (2*s)) i) p := by
      apply (tree_eq hd (even_two_mul s) _ ha i).mpr
      rw [show 2*s/2=s by omega]
      exact ht i hi
    have z := (moment_iff (2*s) r).mp (h _ _ hd (even_two_mul s) hr _ ha tt)
    rw [show 2*s/2=s by omega] at z
    unfold moment_flag at z
    push_cast at z
    exact z

end Sub.S4464
