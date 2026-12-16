import Audit.A4292
import Audit.A4292s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4424

open Audit.A4292.Friedman0405020WalkReadback
open Audit.A4292.Friedman0405020LateReadback (walkFeasible initialNaming countSmallClass classPolynomialBound)
open Audit.A4292s39 Finset
open scoped Classical

variable {d k n m : ℕ}

def other (w : WordD d k) : Word (d/2) k := fun i => ((w i).1,!(w i).2)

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

abbrev Named (w : WordD d k) (r : ℕ) :=
  {t : Visits k (k+1) // initialNaming t ∧ walkFeasible (other w) t ∧ order (other w) t ≤ (r:ℤ)-1}

abbrev Shapes (w : WordD d k) (r : ℕ) :=
  {R : Shape k // possible w R ∧ orderW w R ≤ (r:ℤ)-1}

theorem classes_eq (w : WordD d k) (r : ℕ) :
    Nat.card (Shapes w r) = countSmallClass (other w) r := by
  let f : Named w r → Shapes w r := fun t =>
    ⟨shape t.val,by
      obtain ⟨g,hg⟩ := (other_feasible _ _).mp t.property.2.1
      exact ⟨_,_,g,rfl,hg⟩,by rw [same_order];exact t.property.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro t u h
      exact Subtype.ext (naming_unique _ _ t.property.1 u.property.1 (congrArg Subtype.val h))
    · rintro ⟨R,⟨n,t,g,rfl,hg⟩,b⟩
      obtain ⟨u,hu,he⟩ := first_naming t
      have ok := (other_feasible w u).mpr (move_follows w t u he.symm g hg)
      rw [←he,same_order] at b
      exact ⟨⟨u,hu,ok,b⟩,Subtype.ext he⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  unfold Named countSmallClass
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem better_bound (k r : ℕ) (hk : 2 ≤ k) :
    3 * classPolynomialBound k r ≤ 4 * k^(2*r) := by
  induction r with
  | zero => simp [classPolynomialBound]
  | succ r ih =>
    have tr : k.choose (r+1) * k^(r+1) ≤ k^(2*(r+1)) := by
      rw [two_mul,pow_add k (r+1) (r+1)]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    have m : 4 * k^(2*r) ≤ k^(2*(r+1)) := by
      rw [Nat.mul_succ,pow_add,mul_comm]
      exact Nat.mul_le_mul_left _ (show 4 ≤ k^2 by nlinarith)
    have a : classPolynomialBound k (r+1) =
        classPolynomialBound k r + k.choose (r+1)*k^(r+1) := sum_range_succ _ _
    rw [a]
    omega

theorem one_bound (r : ℕ) : classPolynomialBound 1 r ≤ 2 := by
  induction r with
  | zero => simp [classPolynomialBound]
  | succ r ih =>
    cases r with
    | zero => simp [classPolynomialBound,sum_range_succ]
    | succ r =>
      have h : classPolynomialBound 1 (r+1+1) = classPolynomialBound 1 (r+1) +
          (1:ℕ).choose (r+1+1) * 1^(r+1+1) := sum_range_succ _ _
      simpa [h,Nat.choose_eq_zero_of_lt (by omega : 1 < r+1+1)] using ih

theorem transfer_reduced (h : Audit.A4292s39.claim_1) (r s k : ℕ)
    (hs : 0 < s) (hk : 0 < k) (w : Word s k) (hw : irreducible w) :
    countSmallClass w r ≤ classPolynomialBound k r := by
  have aux (d : ℕ) (hd : 0 < d) (he : Even d) (a : Word (d/2) k) (ha : irreducible a) :
      countSmallClass a r ≤ classPolynomialBound k r := by
    let z : WordD d k := fun i => ((a i).1,!(a i).2)
    have eq : other z = a := by funext i; simp [z,other]
    obtain ⟨C,_,v⟩ := h r
    have bound : Nat.card (Shapes z r) ≤ classPolynomialBound k r :=
      (v d hd he k hk z ((other_irred _).mp (eq.symm ▸ ha))).1
    rw [classes_eq,eq] at bound
    exact bound
  have lift : ∀ t, t = 2*s/2 → ∀ a : Word t k, irreducible a →
      countSmallClass a r ≤ classPolynomialBound k r := by
    rintro _ rfl
    exact aux (2*s) (by omega) (even_two_mul _)
  exact lift s (by omega) w hw

theorem solution : Audit.A4292.claim_39 ↔ Audit.A4292s39.claim_1 := by
  constructor
  · rintro ⟨C,hC,h⟩ r
    refine ⟨C,hC,?_⟩
    intro d hd he k hk w hw
    have a := h r (d/2) k (by have := Nat.even_iff.mp he;omega) hk (other w) ((other_irred w).mpr hw)
    refine ⟨?_,a.2.1⟩
    exact (classes_eq w r).le.trans a.1
  · intro h
    refine ⟨2,by norm_num,?_⟩
    intro r s k hs hk w hw
    have good (h2 : 2 ≤ k) :
        (classPolynomialBound k r : ℝ) ≤ 4/3 * (k:ℝ)^(2*r) := by
      have z : 3*(classPolynomialBound k r : ℝ) ≤ 4*(k:ℝ)^(2*r) := by exact_mod_cast better_bound k r h2
      linarith
    refine ⟨transfer_reduced h _ _ _ hs hk w hw,?_,good⟩
    by_cases h2 : 2 ≤ k
    · exact (good h2).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    · have e : k = 1 := by omega
      subst k
      simpa using (show (classPolynomialBound 1 r : ℝ) ≤ 2 by exact_mod_cast one_bound r)

end Sub.S4424
