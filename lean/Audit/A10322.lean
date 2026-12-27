import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10322

open Polynomial Finset Filter
open scoped Classical Topology Pointwise
variable {k s : ℕ}

-- Rational polynomials with integer values at nonnegative integers.
structure Curve where
  p : Polynomial ℚ
  u : ℕ → ℤ
  zero : u 0=0
  spec : ∀ n : ℕ, p.eval (n:ℚ)=(u n:ℚ)

abbrev Family := ℕ → Finset (List ℕ → Curve)
abbrev Colour (k : ℕ) := ℤ → Fin k

variable {R : Type} [CommRing R]
def thick (T : Set R) := ∀ A : Finset R, ∃ x : R, ∀ a ∈ A, x+a ∈ T
def piece (T : Set R) := ∃ K : Finset R, thick {x | ∃ t ∈ K, x+t ∈ T}


-- Topological statements for positive integral slopes or nonzero slopes.
abbrev Action (R X : Type) := R → R → X → X
variable {X₀ : Type} [TopologicalSpace X₀]
def system (P : R → Prop) (T : Action R X₀) :=
  (∀ a b, P a → Continuous (T a b)) ∧
  ∀ a b c d, P a → P c → ∀ x, T a b (T c d x)=T (a*c) (a*d+b) x
def openEmb (P : R → Prop) (T : Action R X₀) :=
  ∀ a b, P a → IsOpenMap (T a b) ∧ Function.Injective (T a b)
def orbitCl (T : Action R X₀) (x : X₀) := closure (Set.range fun z => T 1 z x)
def manyMin (T : Action R X₀) :=
  Dense {x | ∀ y ∈ orbitCl T x, orbitCl T y = orbitCl T x}
def posSlope (a : ℤ) := 0 < a

-- left has length j. The suffix v is x_{j+1},...,x_s.
-- w ++ [n] is its initial block ending at x_i. The remaining right may be empty.
def dynamic (F : Family) (T : Action ℤ X₀) (U : Set X₀) (l : List ℕ) :=
  ∃ z ∈ U, ∀ (left v w : List ℕ) (n : ℕ) (right : List ℕ),
    l = left ++ v → v = (w ++ [n]) ++ right →
    ∀ g ∈ F (w.length+1), ∃ y ∈ U, T (v.prod:ℤ) 0 (T 1 ((g w).u n) y) = z

-- [REPAIR] Implicit nonemptiness: §4 starts with a nonempty U₁ (L439,452).
-- The empty system could not have the asserted nonempty intersection.
def claim_1 : Prop := ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] (T : Action ℤ X), system posSlope T → manyMin T → openEmb posSlope T →
    ∀ s : ℕ, 0 < s → ∀ (F : Family) (W : Set (Set X)), (∀ U ∈ W, IsOpen U) → ⋃₀ W=Set.univ →
      ∃ U ∈ W, {l : List ℕ | l.length=s ∧ (∀ i ∈ l, 0 < i) ∧ dynamic F T U l}.Infinite

-- The sets in §2 are subsets of the positive integers.
def positiveSet (E : Set ℤ) := ∀ x ∈ E, 0 < x
def syndeticN (S : Set ℤ) := positiveSet S ∧
  ∃ K : Finset ℤ, (∀ t ∈ K, 0 < t) ∧ ∀ x : ℤ, 0 < x → ∃ t ∈ K, x+t ∈ S
def thickN (H : Set ℤ) := positiveSet H ∧
  ∀ r : ℕ, ∃ a : ℤ, 0 < a ∧ ∀ i : ℤ, 0 ≤ i → i ≤ r → a+i ∈ H
def piecewiseN (E : Set ℤ) := ∃ S H, syndeticN S ∧ thickN H ∧ E=S ∩ H

-- [REPAIR] Symbol misprint: the unbound S in L516 denotes E from L515.
-- L536–540 applies this result to the same B_(i−1) in both positions.
def claim_2 : Prop := ∀ E : Set ℤ, positiveSet E → piecewiseN E →
  ∀ F : Finset ℕ, (∀ i ∈ F, 0 < i) →
    let S := E
    ∃ n : ℕ, 0 < n ∧ piecewiseN {x | x ∈ S ∧ ∀ m ∈ F, x+(m:ℤ)*n ∈ S}


abbrev Curves := Finset Curve
noncomputable def slide (c h : Curve) (t : ℕ) : Curve where
  p := c.p.comp (X+C (t:ℚ))-C (c.u t:ℚ)-h.p
  u i := c.u (i+t)-c.u t-h.u i
  zero := by simp [h.zero]
  spec := by
    intro i
    simp only [eval_sub,eval_comp,eval_add,eval_X,eval_C,Int.cast_sub,h.spec,
      ← Nat.cast_add,c.spec]

noncomputable def tags (P : Curves) (i : ℕ) :=
  (P.filter fun c => c.p.natDegree=i).image fun c => c.p.leadingCoeff

noncomputable def rank (P : Curves) : Colex (ℕ →₀ ℕ) :=
  toColex (Finsupp.onFinset (P.image fun c => c.p.natDegree) (fun i => (tags P i).card) (by
    intro i h
    obtain ⟨_,t⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨c,w,_⟩ := mem_image.mp t
    exact mem_image.mpr ⟨c,(mem_filter.mp w).1,(mem_filter.mp w).2⟩))

noncomputable def shrink (P : Curves) (h : Curve) (T : Finset ℕ) :=
  ((P ×ˢ T).image (fun w => slide w.1 h w.2)).filter (fun q => 0 < q.p.natDegree)

theorem slideHigh {c h : Curve} (p : h.p.natDegree < c.p.natDegree) (t) :
    (slide c h t).p.natDegree=c.p.natDegree ∧ (slide c h t).p.leadingCoeff=c.p.leadingCoeff := by
  let q := c.p.comp (X+C (t:ℚ))-C (c.u t:ℚ)
  have a : (c.p.comp (X+C (t:ℚ))).natDegree=c.p.natDegree := by rw [natDegree_comp,natDegree_X_add_C,mul_one]
  have b : (C (c.u t:ℚ)).natDegree < (c.p.comp (X+C (t:ℚ))).natDegree := by rw [a,natDegree_C];omega
  have w : q.natDegree=c.p.natDegree := (natDegree_sub_eq_left_of_natDegree_lt b).trans a
  have r : h.p.natDegree < q.natDegree := p.trans_eq w.symm
  refine ⟨(natDegree_sub_eq_left_of_natDegree_lt r).trans w,?_⟩
  change (q-h.p).leadingCoeff=_
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree r)]
  unfold q
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree b),leadingCoeff_comp (by rw [natDegree_X_add_C];decide)]
  rw [leadingCoeff_X_add_C,one_pow,mul_one]

theorem slideSame {c h : Curve} {t} (e : c.p.natDegree=h.p.natDegree)
    (p : 0 < h.p.natDegree) (b : (slide c h t).p.natDegree=h.p.natDegree) :
    (slide c h t).p.leadingCoeff=c.p.leadingCoeff-h.p.leadingCoeff := by
  have d : (c.p.comp (X+C (t:ℚ))).natDegree=h.p.natDegree := by rw [natDegree_comp,natDegree_X_add_C,mul_one,e]
  rw [←coeff_natDegree,b]
  simp only [slide,coeff_sub]
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using p : (C (c.u t:ℚ)).natDegree < h.p.natDegree)]
  rw [sub_zero,coeff_natDegree,← d,coeff_natDegree,leadingCoeff_comp (by rw [natDegree_X_add_C];decide)]
  rw [leadingCoeff_X_add_C,one_pow,mul_one]

variable {P : Curves} {h : Curve} {A : Finset ℕ}

theorem slideBound (c h : Curve) (t) :
    (slide c h t).p.natDegree ≤ max c.p.natDegree h.p.natDegree := by
  unfold slide
  refine (natDegree_sub_le _ _).trans (max_le_max ?_ le_rfl)
  refine (natDegree_sub_le _ _).trans ?_
  rw [natDegree_comp,natDegree_X_add_C,natDegree_C,mul_one,max_eq_left (Nat.zero_le _)]

theorem tagsHigher {i} (d : h.p.natDegree < i) (t : 0 ∈ A) :
    tags (shrink P h A) i=tags P i := by
  ext b
  constructor
  · intro m
    obtain ⟨u,e,rfl⟩ := mem_image.mp m
    obtain ⟨w,s⟩ := mem_filter.mp e
    obtain ⟨⟨c,j⟩,v,rfl⟩ := mem_image.mp (mem_filter.mp w).1
    change (slide c h j).p.natDegree=i at s
    have p := slideBound c h j
    have a := slideHigh (h:=h) (c:=c) (by omega) j
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨(mem_product.mp v).1,a.1.symm.trans s⟩,a.2.symm⟩
  intro m
  obtain ⟨c,v,rfl⟩ := mem_image.mp m
  obtain ⟨w,e⟩ := mem_filter.mp v
  have a := slideHigh (h:=h) (c:=c) (by omega) 0
  have q := a.1.trans e
  exact mem_image.mpr ⟨slide c h 0,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_image.mpr ⟨(c,0),mem_product.mpr ⟨w,t⟩,rfl⟩,by omega⟩,q⟩,a.2⟩

theorem rankDrop (t : 0 ∈ A) (w : h ∈ P) (p : 0 < h.p.natDegree)
    (low : ∀ c ∈ P, h.p.natDegree ≤ c.p.natDegree) : rank (shrink P h A) < rank P := by
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨h.p.natDegree,fun i d => congrArg Finset.card (tagsHigher (P:=P) d t),?_⟩
  let D := tags P h.p.natDegree
  have s : tags (shrink P h A) h.p.natDegree ⊆
      (D.erase h.p.leadingCoeff).image (fun b => b-h.p.leadingCoeff) := by
    intro b m
    obtain ⟨u,e,rfl⟩ := mem_image.mp m
    obtain ⟨w,s⟩ := mem_filter.mp e
    obtain ⟨⟨c,j⟩,v,rfl⟩ := mem_image.mp (mem_filter.mp w).1
    change (slide c h j).p.natDegree=h.p.natDegree at s
    have x := (mem_product.mp v).1
    have z : c.p.natDegree=h.p.natDegree := by
      apply le_antisymm _ (low _ x)
      by_contra! y
      exact y.ne (s.symm.trans (slideHigh y j).1)
    have a := slideSame z p s
    refine mem_image.mpr ⟨c.p.leadingCoeff,mem_erase.mpr ⟨?_,
      mem_image.mpr ⟨c,mem_filter.mpr ⟨x,z⟩,rfl⟩⟩,a.symm⟩
    intro y
    rw [y,sub_self,leadingCoeff_eq_zero] at a
    rw [a,natDegree_zero] at s
    omega
  have e : h.p.leadingCoeff ∈ D := mem_image.mpr ⟨h,mem_filter.mpr ⟨w,rfl⟩,rfl⟩
  exact ((card_le_card s).trans card_image_le).trans_lt (card_lt_card (erase_ssubset e))

def recurrent (P : Curves) := ∀ k, ∀ f : Colour k,
  ∃ (z : ℤ) (y : ℕ), 0 < y ∧ ∀ p ∈ P, f (z+p.u y)=f z
def avoids (P : Curves) (f : Colour k) := ∀ z y, 0 < y →
  ¬∀ p ∈ P, f (z+p.u y)=f z

theorem flat {p : Curve} (a : p.p.natDegree=0) (x : ℕ) : p.u x=0 := by
  have u : (p.u x:ℚ)=p.u 0 := by
    rw [←p.spec,←p.spec,eq_C_of_natDegree_eq_zero a,eval_C,eval_C]
  rw [p.zero,Int.cast_zero] at u
  exact_mod_cast u

theorem compactCol {X : Type} [Countable X] (F : ℕ → X → Fin k) :
    ∃ (g : X → Fin k) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ x, ∀ᶠ i in atTop, F (φ i) x=g x := by
  obtain ⟨g,φ,h,v⟩ := SeqCompactSpace.tendsto_subseq F
  refine ⟨g,φ,h,fun x => ?_⟩
  exact (tendsto_pi_nhds.mp v x).eventually
    (show ∀ᶠ a in 𝓝 (g x), a=g x by simp [nhds_discrete])

def focus (P : Curves) (f : Colour k) (r : ℕ) :=
  ∃ (x : ℤ) (m : Fin r → ℕ) (c : Fin r → Fin k), Function.Injective c ∧
    ∀ i, 0 < m i ∧ ∀ p ∈ P, f (x+p.u (m i))=c i
theorem shifted {f : Colour k} (u : avoids P f)
    (b : ∀ t : ℕ, recurrent (shrink P h (Iic t))) :
    ∃ g : Colour k, avoids P g ∧ ∀ M : ℕ, ∃ (x : ℤ) (y : ℕ), 0 < y ∧
      ∀ p ∈ P, ∀ t ≤ M, ∀ z ∈ Icc (-(M:ℤ)) M,
        f (x+z+(slide p h t).u y)=g z := by
  let W := fun t : ℕ => Icc (-(t:ℤ)) t
  let E := fun t => Fintype.equivFin (↥(W t) → Fin k)
  choose x y p w using fun t => b t _ (fun z => E t fun j => f (z+j.val))
  obtain ⟨g,φ,a,r⟩ := compactCol (fun i z => f (x i+z))
  refine ⟨g,?_,?_⟩
  · intro z t m d
    have c : ∀ᶠ i in atTop, ∀ v ∈ P, f (x (φ i)+(z+v.u t))=g (z+v.u t) :=
      (eventually_all_finset _).mpr fun _ _ => r _
    obtain ⟨i,l,e⟩ := (c.and (r z)).exists
    exact u _ t m fun v q => by rw [add_assoc,l v q,d v q,e]
  intro M
  have c : ∀ᶠ i in atTop, ∀ v ∈ W M, f (x (φ i)+v)=g v :=
    (eventually_all_finset _).mpr fun _ _ => r _
  obtain ⟨i,l,e⟩ := (c.and (eventually_ge_atTop M)).exists
  refine ⟨x (φ i),y (φ i),p _,?_⟩
  intro v s t d z j
  have m := e.trans (a.id_le i)
  rcases (slide v h t).p.natDegree.eq_zero_or_pos with z0|z1
  · rw [flat z0,add_zero,l _ j]
  have q : slide v h t ∈ shrink P h (Iic (φ i)) :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(v,t),mem_product.mpr ⟨s,mem_Iic.mpr (d.trans m)⟩,rfl⟩,z1⟩
  have a0 : z ∈ W (φ i) := by simp only [W,mem_Icc] at *;omega
  rw [←l _ j,add_right_comm]
  exact congrFun ((E _).injective (w _ _ q)) ⟨z,a0⟩

theorem focusing (b : ∀ t : ℕ, recurrent (shrink P h (Iic t))) (r : ℕ)
    (f : Colour k) (a : avoids P f) : focus P f r := by
  induction r generalizing f with
  | zero => exact ⟨0,Fin.elim0,Fin.elim0,fun {i} => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨g,q,s⟩ := shifted a b
    obtain ⟨z,m,c,inj,t⟩ := ih g q
    have avoid (i) : g z ≠ c i := fun w => q z (m i) (t i).1
      fun p v => ((t i).2 p v).trans w.symm
    have r0 (i : ℤ) : ∀ᶠ n : ℕ in atTop, i ∈ Icc (-(n:ℤ)) n := by
      filter_upwards [eventually_ge_atTop i.natAbs] with n v
      rw [mem_Icc];omega
    have w : ∀ᶠ n : ℕ in atTop, ∀ i, m i ≤ n ∧ ∀ p ∈ P, z+p.u (m i) ∈ Icc (-(n:ℤ)) n :=
      eventually_all.mpr fun i => (eventually_ge_atTop (m i)).and
        ((eventually_all_finset _).mpr fun _ _ => r0 _)
    obtain ⟨M,v,d⟩ := (w.and (r0 z)).exists
    obtain ⟨x,y,pos,u⟩ := s M
    refine ⟨x+z-h.u y,Fin.cons y (fun i => y+m i),Fin.cons (g z) c,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · exact fun l => False.elim (avoid _ l)
      · exact fun l => False.elim (avoid _ l.symm)
      exact fun l => congrArg Fin.succ (inj l)
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨pos,fun p l => ?_⟩
      have e := u p l 0 (Nat.zero_le _) z d
      change f (x+z-h.u y + p.u y)=g z
      rw [←e]
      congr 1
      simp [slide,p.zero]
      ring
    | succ i =>
      refine ⟨Nat.add_pos_left pos _,fun p l => ?_⟩
      have e := u p l (m i) (v i).1 _ ((v i).2 p l)
      refine Eq.trans ?_ (e.trans ((t i).2 p l))
      change f (x+z-h.u y+p.u (y+m i))=_
      congr 1
      simp only [slide]
      ring

theorem polynomialVDW (P : Curves) (hp : ∀ p ∈ P, 0 < p.p.natDegree) : recurrent P := by
  induction P using (InvImage.wf rank wellFounded_lt).induction with
  | h P ih =>
    intro k f
    rcases P.eq_empty_or_nonempty with s|s
    · exact ⟨0,1,one_pos,by simp [s]⟩
    obtain ⟨h,v,l⟩ := exists_min_image P (fun p => p.p.natDegree) s
    have b (t : ℕ) : recurrent (shrink P h (Iic t)) :=
      ih _ (rankDrop (mem_Iic.mpr (Nat.zero_le t)) v (hp h v) l)
        (fun _ g => (mem_filter.mp g).2)
    by_contra no
    have a : avoids P f := fun z y p r => no ⟨z,y,p,r⟩
    obtain ⟨_,_,c,t,_⟩ := focusing b (k+1) f a
    have e := Fintype.card_le_of_injective c t
    simp at e

theorem recurrence (P : Curves) : recurrent P := by
  intro k f
  obtain ⟨x,y,w,b⟩ := polynomialVDW (P.filter fun p => 0 < p.p.natDegree)
    (fun _ h => (mem_filter.mp h).2) k f
  refine ⟨x,y,w,fun p h => ?_⟩
  rcases p.p.natDegree.eq_zero_or_pos with a|a
  · rw [flat a,add_zero]
  exact b _ (mem_filter.mpr ⟨h,a⟩)


variable {E B D : Set R}

theorem pieceMono (h : piece E) (s : E ⊆ B) : piece B := by
  obtain ⟨K,v⟩ := h
  refine ⟨K,fun F => ?_⟩
  obtain ⟨x,p⟩ := v F
  refine ⟨x,fun a g => ?_⟩
  obtain ⟨y,d,u⟩ := p a g
  exact ⟨y,d,s u⟩

theorem noPiece : ¬piece (∅ : Set R) := by
  rintro ⟨_,b⟩
  obtain ⟨x,t⟩ := b {0}
  obtain ⟨_,_,m⟩ := t 0 (mem_singleton_self _)
  exact m

theorem pieceUnion (v : piece (E ∪ B)) : piece E ∨ piece B := by
  obtain ⟨K,w⟩ := v
  by_cases p : piece E
  · exact Or.inl p
  right
  refine ⟨K,fun F => ?_⟩
  have no : ¬thick {x | ∃ t ∈ F+K, x+t ∈ E} := fun q => p ⟨_,q⟩
  unfold thick at no
  push Not at no
  obtain ⟨T,h⟩ := no
  obtain ⟨x,b⟩ := w (T+F)
  obtain ⟨y,a,d⟩ := h x
  refine ⟨x+y,fun i l => ?_⟩
  obtain ⟨t,m,g⟩ := b (y+i) (mem_add.mpr ⟨_,a,_,l,rfl⟩)
  rw [←add_assoc] at g
  exact ⟨t,m,g.resolve_left (fun e => d ⟨_,mem_add.mpr ⟨_,l,_,m,rfl⟩,by rwa [←add_assoc]⟩)⟩

theorem splitPiece {I : Type} (S : Finset I) (c : I → Set R) (h : piece E)
    (b : ∀ x ∈ E, ∃ i ∈ S, x ∈ c i) : ∃ i ∈ S, piece (c i) := by
  have w : piece (⋃ i ∈ S, c i) := by
    refine pieceMono h (fun x v => ?_)
    obtain ⟨i,l,d⟩ := b x v
    exact Set.mem_iUnion₂.mpr ⟨i,l,d⟩
  clear b
  induction S using Finset.induction_on with
  | empty => simp at w;exact False.elim (noPiece w)
  | @insert i S n ih =>
    have w' : piece (c i ∪ ⋃ j ∈ S, c j) := by
      refine pieceMono w ?_
      intro x m
      obtain ⟨j,g,d⟩ := Set.mem_iUnion₂.mp m
      rcases mem_insert.mp g with rfl|b
      · exact .inl d
      exact .inr (Set.mem_iUnion₂.mpr ⟨_,b,d⟩)
    rcases pieceUnion w' with t|t
    · exact ⟨i,mem_insert_self _ _,t⟩
    obtain ⟨j,p,q⟩ := ih t
    exact ⟨j,mem_insert_of_mem p,q⟩

noncomputable def window (M : ℕ) := Icc (-(M:ℤ)) M
theorem finiteBound (P : Curves) (k : ℕ) :
    ∃ M : ℕ, ∀ f : Colour k, ∃ z ∈ window M, ∃ y ∈ Icc 1 M,
      ∀ p ∈ P, f (z+p.u y)=f z := by
  by_contra! no
  choose f h using no
  obtain ⟨g,φ,d,t⟩ := compactCol f
  obtain ⟨z,y,w,v⟩ := recurrence P k g
  have a : ∀ᶠ i in atTop, ∀ p ∈ P, f (φ i) (z+p.u y)=g (z+p.u y) :=
    (eventually_all_finset _).mpr fun _ _ => t _
  obtain ⟨i,b,c,e⟩ := (a.and ((t z).and (eventually_ge_atTop (z.natAbs+y)))).exists
  have l : i ≤ φ i := d.id_le _
  obtain ⟨p,q,u⟩ := h (φ i) z (by unfold window;rw [mem_Icc];omega)
    y (mem_Icc.mpr ⟨w,by omega⟩)
  exact u ((b p q).trans ((v p q).trans c.symm))

def zone (E : Set ℤ) (P : Curves) (n : ℕ) :=
  {z | z ∈ E ∧ ∀ p ∈ P, z+p.u n ∈ E}
theorem recurPiece {E : Set ℤ} (p : piece E) (P : Curves) :
    ∃ n : ℕ, 0 < n ∧ piece (zone E P n) := by
  obtain ⟨K,h⟩ := p
  obtain ⟨u,t⟩ := h {0}
  obtain ⟨j,b,_⟩ := t 0 (by simp)
  let : Nonempty ↥K := ⟨⟨j,b⟩⟩
  let e := Fintype.equivFin ↥K
  obtain ⟨M,w⟩ := finiteBound P (Fintype.card ↥K)
  let A := Icc 1 M
  let V := insert (0:ℤ) ((P ×ˢ A).image fun q => q.1.u q.2)
  let D := {x | ∃ y ∈ A, x ∈ zone E P y}
  have pw : piece D := by
    refine ⟨window M+K,fun S => ?_⟩
    obtain ⟨x,hx⟩ := h (S+(window M+V))
    refine ⟨x,fun s hs => ?_⟩
    have z : ∀ i ∈ window M+V, ∃ j : ↥K, x+s+i+j.val ∈ E := by
      intro i m
      obtain ⟨j,l,d⟩ := hx (s+i) (mem_add.mpr ⟨s,hs,i,m,rfl⟩)
      exact ⟨⟨j,l⟩,by rwa [add_assoc x s]⟩
    choose! f hf using z
    obtain ⟨r,a,n,g,c⟩ := w (e ∘ f)
    have rr : r ∈ window M+V :=
      mem_add.mpr ⟨r,a,0,mem_insert_self _ _,add_zero _⟩
    refine ⟨r+(f r).val,mem_add.mpr ⟨_,a,_,(f r).property,rfl⟩,n,g,?_,?_⟩
    · rw [←add_assoc]
      exact hf r rr
    intro v d
    have l : r+v.u n ∈ window M+V := mem_add.mpr ⟨r,a,_,mem_insert_of_mem
      (mem_image.mpr ⟨(v,n),mem_product.mpr ⟨d,g⟩,rfl⟩),rfl⟩
    have u := hf _ l
    rw [show f (r+v.u n)=f r from e.injective (c v d)] at u
    rw [show x+s+(r+(f r).val)+v.u n = x+s+(r+v.u n)+(f r).val by ring]
    exact u
  obtain ⟨n,v,q⟩ := splitPiece A (zone E P) pw (fun _ h => h)
  exact ⟨n,(mem_Icc.mp v).1,q⟩

noncomputable def linear (m : ℤ) : Curve where
  p := C (m:ℚ)*X
  u i := m*i
  zero := by simp
  spec := by intro i;simp


-- Relate the definition by intervals and bounded gaps to finite shifts on ℤ.
theorem finiteShifts {E : Set ℤ} (p : piecewiseN E) : piece E := by
  obtain ⟨S,H,⟨_,K,positive,cover⟩,⟨_,wide⟩,rfl⟩ := p
  refine ⟨K,fun A => ?_⟩
  obtain ⟨b,lo⟩ := A.finite_toSet.bddBelow
  obtain ⟨c,hi⟩ := (A+K).finite_toSet.bddAbove
  obtain ⟨a,ha,v⟩ := wide (c-b).natAbs
  refine ⟨a-b,fun i t => ?_⟩
  have bi : b ≤ i := lo t
  obtain ⟨j,q,w⟩ := cover (a-b+i) (by omega)
  have ij : i+j ≤ c := hi (mem_add.mpr ⟨i,t,j,q,rfl⟩)
  have pj := positive _ q
  refine ⟨j,q,w,?_⟩
  rw [show a-b+i+j=a+(i+j-b) by ring]
  exact v _ (by omega) (by omega)

theorem intervals {E : Set ℤ} (h : positiveSet E) (p : piece E) : piecewiseN E := by
  obtain ⟨K,v⟩ := p
  obtain ⟨b,lo⟩ := K.finite_toSet.bddBelow
  let L := K.image fun t => t-b+1
  have pos : ∀ t ∈ L, 0 < t := by
    intro t m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    have : b ≤ i := lo u
    omega
  let Q := {x : ℤ | ∃ j ∈ L, x+j ∈ E}
  have wide : thick Q := by
    intro A
    obtain ⟨x,u⟩ := v A
    refine ⟨x+b-1,fun i m => ?_⟩
    obtain ⟨j,t,w⟩ := u i m
    exact ⟨j-b+1,mem_image.mpr ⟨j,t,rfl⟩,by convert w using 1;ring⟩
  let S := E ∪ (Set.Ioi (0:ℤ) \ Q)
  let H := E ∪ (Set.Ioi (0:ℤ) ∩ Q)
  refine ⟨S,H,⟨fun x m => m.elim (h x) (fun a => a.1),insert 1 (L.image fun j => 1+j),?_,?_⟩,
    ⟨fun x m => m.elim (h x) (fun a => a.1),?_⟩,?_⟩
  · intro j t
    rcases mem_insert.mp t with rfl|u
    · exact one_pos
    obtain ⟨i,m,rfl⟩ := mem_image.mp u
    exact add_pos one_pos (pos _ m)
  · intro x hx
    by_cases q : x+1 ∈ Q
    · obtain ⟨j,m,t⟩ := q
      exact ⟨1+j,mem_insert_of_mem (mem_image.mpr ⟨_,m,rfl⟩),.inl (by rwa [←add_assoc])⟩
    exact ⟨1,mem_insert_self _ _,.inr ⟨add_pos hx one_pos,q⟩⟩
  · intro r
    obtain ⟨c,hi⟩ := L.finite_toSet.bddAbove
    obtain ⟨x,u⟩ := wide (insert 0 (Icc c (c+(r:ℤ))))
    obtain ⟨j,t,w⟩ := u 0 (mem_insert_self _ _)
    have : j ≤ c := hi t
    have g := h _ w
    refine ⟨x+c,by omega,fun i a d => .inr ⟨show 0 < x+c+i by omega,?_⟩⟩
    rw [add_assoc]
    exact u _ (mem_insert_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩))
  ext x
  simp [S,H]
  tauto

theorem prove_claim_2 : claim_2 := by
  intro E h p F _
  obtain ⟨n,w,t⟩ := recurPiece (finiteShifts p) (F.image (fun m : ℕ => linear m))
  refine ⟨n,w,intervals (fun x u => h _ u.1) (pieceMono t ?_)⟩
  exact fun x u => ⟨u.1,fun m v => u.2 (linear m) (mem_image_of_mem (fun m : ℕ => linear m) v)⟩


noncomputable def shear (c : Curve) (a : ℤ) (m : ℕ) : Curve where
  p := C (a:ℚ)*c.p.comp (C (m:ℚ)*X)
  u i := a*c.u (m*i)
  zero := by simp [c.zero]
  spec := by
    intro i
    simp only [eval_mul,eval_C,eval_comp,eval_X,Int.cast_mul,←Nat.cast_mul,c.spec]

theorem cutEnd {u v : List ℕ} {n b : ℕ} (t : u++[n] <+: v++[b]) :
    u++[n] <+: v ∨ (u=v ∧ n=b) := by
  obtain ⟨l,e⟩ := t
  have aux {x y : List ℕ} {i j : ℕ} (g : x++[i]=y++[j]) : x=y ∧ i=j := by
    have h := congrArg List.reverse g
    simp at h
    exact ⟨h.2,h.1⟩
  rcases List.eq_nil_or_concat l with rfl|⟨w,i,rfl⟩
  · rw [List.append_nil] at e
    exact .inr (aux e)
  rw [List.concat_eq_append,←List.append_assoc] at e
  exact .inl ⟨w,(aux e).1⟩

noncomputable def demands (F : Family) (a d : ℕ) (l : List ℕ) : Curves :=
  l.tails.toFinset.biUnion fun v => (F (v.length+1)).image
    fun g => shear (g v) (↑(v.prod*a:ℕ)) (a*d)


variable {T : Action ℤ X₀} {U : Set X₀}

theorem Tidentity (S : system posSlope T) (O : openEmb posSlope T) (x : X₀) :
    T 1 0 x=x := by
  apply (O 1 0 one_pos).2
  simpa using S.2 1 0 1 0 one_pos one_pos x

def meeting (T : Action ℤ X₀) (U : Set X₀) (P : Curves) (n : ℕ) :=
  U ∩ ⋂ p ∈ P, T 1 (p.u n) '' U

-- Compactness gives a finite choice of return translations on a minimal orbit.
-- Colour negative orbit times by these translations to obtain positive shifts.
theorem openReturn [CompactSpace X₀] (S : system posSlope T)
    (D : manyMin T) (O : openEmb posSlope T)
    (o : IsOpen U) (e : U.Nonempty) (P : Curves) :
    ∃ n : ℕ, 0 < n ∧ IsOpen (meeting T U P n) ∧ (meeting T U P n).Nonempty := by
  obtain ⟨x,minx,xu⟩ := D.exists_mem_open o e
  have xx : x ∈ orbitCl T x := subset_closure (Set.mem_range.mpr ⟨0,Tidentity S O x⟩)
  let V (t : ℤ) := T 1 t ⁻¹' U
  have cov : orbitCl T x ⊆ ⋃ t, V t := by
    intro y hy
    have w : x ∈ orbitCl T y := by rw [minx y hy];exact xx
    obtain ⟨z,v,⟨t,rfl⟩⟩ := mem_closure_iff.mp w U o xu
    exact Set.mem_iUnion.mpr ⟨t,v⟩
  obtain ⟨K,h⟩ := isClosed_closure.isCompact.elim_finite_subcover V
    (fun t => o.preimage (S.1 _ _ one_pos)) cov
  have returns (z : ℤ) : ∃ t : ↥K, T 1 t.val (T 1 (-z) x) ∈ U := by
    obtain ⟨t,q,v⟩ := Set.mem_iUnion₂.mp (h (subset_closure (Set.mem_range.mpr ⟨-z,rfl⟩)))
    exact ⟨⟨t,q⟩,v⟩
  choose f hf using returns
  let E := Fintype.equivFin ↥K
  obtain ⟨z,n,q,a⟩ := recurrence P _ (E ∘ f)
  refine ⟨n,q,o.inter (isOpen_biInter_finset fun p _ => (O _ _ one_pos).1 _ o),
    _,hf z,Set.mem_iInter₂.mpr ?_⟩
  intro p hp
  refine ⟨_,hf (z+p.u n),?_⟩
  rw [show f (z+p.u n) = f z from E.injective (a _ hp)]
  rw [S.2 _ _ _ _ one_pos one_pos,S.2 _ _ _ _ one_pos one_pos]
  simp only [one_mul]
  rw [S.2 _ _ _ _ one_pos one_pos]
  congr 1
  ring


variable {F : Family} {a b : ℕ} {z : X₀} {l v : List ℕ}

def scale (T : Action ℤ X₀) (n : ℕ) := T (n:ℤ) 0

theorem scaleMul (S : system posSlope T) (p : 0 < a) (q : 0 < b) (y : X₀) :
    scale T b (scale T a y) = scale T (a*b) y := by
  unfold scale
  rw [S.2 _ _ _ _ (by exact_mod_cast q : (0:ℤ) < b) (by exact_mod_cast p : (0:ℤ) < a)]
  simp [mul_comm]

theorem scaleShift (S : system posSlope T) (p : 0 < a) (r : ℤ) (y : X₀) :
    T 1 (a*r) (scale T a y) = scale T a (T 1 r y) := by
  have ha : (0:ℤ) < a := by exact_mod_cast p
  unfold scale
  rw [S.2 _ _ _ _ one_pos ha,S.2 _ _ _ _ ha one_pos]
  simp

-- For each proper suffix v of a word, z is the image of some x in U,
-- and x belongs to every additive image determined by an initial block of v.
def track (T : Action ℤ X₀) (F : Family) (U : Set X₀) (z : X₀) (a : ℕ) (l : List ℕ) :=
  ∀ v : List ℕ, v <:+ l → v.length < l.length →
    ∃ x ∈ U, scale T (v.prod*a) x=z ∧
      ∀ (w : List ℕ) (n : ℕ), w++[n] <+: v → ∀ g ∈ F (w.length+1),
        ∃ y ∈ U, T 1 ((g w).u n) y=x

theorem carry (S : system posSlope T) (ha : 0 < a) (p : ∀ i ∈ l, 0 < i)
    (h : track T F U z a l) (q : 0 < b) : track T F U (scale T b z) (a*b) l := by
  intro v t r
  obtain ⟨x,m,e,s⟩ := h v t r
  have pos : 0 < v.prod := List.prod_pos fun i j => p i (t.subset j)
  refine ⟨x,m,?_,s⟩
  rw [←e,scaleMul S (Nat.mul_pos pos ha) q,Nat.mul_assoc]

theorem extendTrack (S : system posSlope T) (O : openEmb posSlope T)
    {B : Set X₀} {d n : ℕ} (ha : 0 < a) (p : ∀ i ∈ l, 0 < i)
    (h : ∀ y ∈ B, track T F U y a l) (r : z ∈ meeting T B (demands F a d l) n)
    (j : 0 < d*n) (s : scale T (d*n) z ∈ U) :
    track T F U (scale T (d*n) z) 1 (l++[a*(d*n)]) := by
  intro v t w
  rcases List.eq_nil_or_concat v with rfl|⟨u,b,rfl⟩
  · refine ⟨_,s,by simp [scale,Tidentity S O],?_⟩
    intro l x q
    simpa using q.length_le
  rw [List.concat_eq_append] at t w ⊢
  obtain ⟨b,e⟩ := t
  rw [←List.append_assoc] at e
  have y := congrArg List.reverse e
  simp at y
  obtain ⟨rfl,y⟩ := y
  have t : u <:+ l := ⟨b,by simpa using congrArg List.reverse y⟩
  have len : u.length < l.length := by simpa using w
  obtain ⟨x,bx,zx,e⟩ := h z r.1 _ t len
  have pos : 0 < u.prod := List.prod_pos fun i m => p i (t.subset m)
  have hp := Nat.mul_pos pos ha
  refine ⟨x,bx,?_,?_⟩
  · rw [←zx,scaleMul S hp j,List.prod_append]
    simp [Nat.mul_assoc]
  intro l' m q g b
  rcases cutEnd q with q|⟨rfl,rfl⟩
  · exact e l' m q g b
  have i : shear (g l') (↑(l'.prod*a:ℕ)) (a*d) ∈ demands F a d l :=
    mem_biUnion.mpr ⟨l',List.mem_toFinset.mpr ((List.mem_tails _ _).mpr t),
      mem_image.mpr ⟨g,b,rfl⟩⟩
  obtain ⟨y,q,g0⟩ := Set.mem_iInter₂.mp r.2 _ i
  obtain ⟨u,bu,yu,_⟩ := h _ q _ t len
  refine ⟨u,bu,?_⟩
  apply (O (↑(l'.prod*a:ℕ)) 0 (by exact_mod_cast hp : (0:ℤ) < ↑(l'.prod*a:ℕ))).2
  change scale T _ _ = scale T _ _
  rw [←scaleShift S hp,yu,zx]
  simpa only [shear,Nat.mul_assoc] using g0

theorem extractDynamic (S : system posSlope T) (O : openEmb posSlope T)
    (ha : 0 < a) (p : ∀ i ∈ l, 0 < i) (h : track T F U z a l)
    (v : List ℕ) (q : v <:+ l) (r : v.length < l.length) : dynamic F T U v := by
  obtain ⟨x,m,e,_⟩ := h [] ⟨l,List.append_nil _⟩ (by simp;omega)
  rw [List.prod_nil,one_mul] at e
  refine ⟨x,m,?_⟩
  intro left t w n right hv ht g hg
  have suf : t <:+ l := (show t <:+ v from ⟨left,hv.symm⟩).trans q
  have len : t.length < l.length := by rw [hv,List.length_append] at r;omega
  obtain ⟨y,_,f,b⟩ := h t suf len
  obtain ⟨u,i,j⟩ := b w n ⟨right,ht.symm⟩ g hg
  have pos : 0 < t.prod := List.prod_pos fun i m => p i (suf.subset m)
  refine ⟨u,i,?_⟩
  rw [j]
  apply (O a 0 (by exact_mod_cast ha : (0:ℤ) < a)).2
  change scale T a (scale T t.prod y) = scale T a x
  rw [scaleMul S pos ha,f,e]


-- Each member of a finite subcover stores its own word of successive products.
-- delay is the product of all factors added since the last visit to that member.
structure Stage (X I : Type) where
  word : I → List ℕ
  delay : I → ℕ
  pool : Set X

variable {I : Type} [Fintype I] {V : I → Set X₀}
def ready (T : Action ℤ X₀) (F : Family) (V : I → Set X₀) (M : ℕ) (B : Stage X₀ I) :=
  IsOpen B.pool ∧ B.pool.Nonempty ∧
  ∀ c, 0 < B.delay c ∧ (∀ i ∈ B.word c, M < i) ∧
    ∀ z ∈ B.pool, track T F (V c) z (B.delay c) (B.word c)

def score (B : Stage X₀ I) := ∑ c, (B.word c).length

theorem advance [CompactSpace X₀] (S : system posSlope T) (D : manyMin T)
    (O : openEmb posSlope T) (o : ∀ i, IsOpen (V i)) (cover : ∀ x, ∃ i, x ∈ V i)
    {B : Stage X₀ I} {M : ℕ} (u : ready T F V M B) :
    ∃ A, ready T F V M A ∧ score A=score B+1 := by
  let d := M+1
  let goals := fun c => demands F (B.delay c) d (B.word c)
  obtain ⟨n,p,op,z,hz⟩ := openReturn S D O u.1 u.2.1 (univ.biUnion goals)
  let E := meeting T B.pool (univ.biUnion goals) n
  let m := d*n
  have l : M < m := Nat.le_mul_of_pos_right _ p
  have h : 0 < m := by omega
  let Y := scale T m '' E
  have g : IsOpen Y := (O m 0 (by exact_mod_cast h : (0:ℤ) < m)).1 E op
  obtain ⟨c,b⟩ := cover (scale T m z)
  let A : Stage X₀ I := ⟨fun i => if i=c then B.word i ++ [B.delay i*m] else B.word i,
    fun i => if i=c then 1 else B.delay i*m,Y ∩ V c⟩
  refine ⟨A,⟨g.inter (o c),⟨_,⟨z,hz,rfl⟩,b⟩,?_⟩,?_⟩
  · intro i
    obtain ⟨a,j,r⟩ := u.2.2 i
    have v : ∀ y ∈ B.word i, 0 < y := fun y w => (Nat.zero_le M).trans_lt (j y w)
    by_cases eq : i=c
    · subst i
      simp only [A]
      refine ⟨one_pos,?_,?_⟩
      · intro y t
        rcases List.mem_append.mp t with x|x
        · exact j _ x
        rw [List.mem_singleton.mp x]
        exact l.trans_le (Nat.le_mul_of_pos_left _ a)
      rintro _ ⟨⟨x,t,rfl⟩,s⟩
      have q : x ∈ meeting T B.pool (goals c) n :=
        ⟨t.1,Set.mem_iInter₂.mpr fun g e =>
          Set.mem_iInter₂.mp t.2 _ (mem_biUnion.mpr ⟨c,mem_univ _,e⟩)⟩
      exact extendTrack S O a v r q h s
    simp only [A,ite_eq_right eq]
    exact ⟨Nat.mul_pos a h,j,by
      rintro _ ⟨⟨x,t,rfl⟩,_⟩
      exact carry S a v (r _ t.1) h⟩
  unfold score
  have e (i) : (A.word i).length=(B.word i).length+(if i=c then 1 else 0) := by
    by_cases t : i=c <;> simp [A,t]
  simp [e,sum_add_distrib]

theorem stages [CompactSpace X₀] [Nonempty X₀] (S : system posSlope T) (D : manyMin T)
    (O : openEmb posSlope T) (o : ∀ i, IsOpen (V i)) (cover : ∀ x, ∃ i, x ∈ V i)
    (F : Family) (M i : ℕ) : ∃ A, ready T F V M A ∧ score A=i := by
  induction i with
  | zero =>
    let A : Stage X₀ I := ⟨fun _ => [],fun _ => 1,Set.univ⟩
    refine ⟨A,⟨isOpen_univ,Set.univ_nonempty,?_⟩,by simp [score,A]⟩
    intro c
    refine ⟨one_pos,by simp [A],?_⟩
    intro x _ l _ h
    simp [A] at h
  | succ i ih =>
    obtain ⟨A,u,e⟩ := ih
    obtain ⟨B,v,w⟩ := advance S D O o cover u
    exact ⟨B,v,by omega⟩

theorem largeTuple [CompactSpace X₀] [Nonempty X₀] (S : system posSlope T) (D : manyMin T)
    (O : openEmb posSlope T) (o : ∀ i, IsOpen (V i)) (cover : ∀ x, ∃ i, x ∈ V i)
    (F : Family) (s M : ℕ) :
    ∃ c, ∃ l : List ℕ, l.length=s ∧ (∀ i ∈ l, M < i) ∧ dynamic F T (V c) l := by
  obtain ⟨A,u,w⟩ := stages S D O o cover F M (Fintype.card I*s+1)
  have large : ∃ c, s < (A.word c).length := by
    by_contra! b
    have v : score A ≤ ∑ _ : I, s := sum_le_sum fun c _ => b c
    rw [w] at v
    simp at v
  obtain ⟨c,m⟩ := large
  let l := (A.word c).drop ((A.word c).length-s)
  have e : l.length=s := by unfold l;rw [List.length_drop];omega
  have q : l <:+ A.word c := List.drop_suffix _ _
  obtain ⟨a,b,t⟩ := u.2.2 c
  obtain ⟨z,hz⟩ := u.2.1
  have p : ∀ i ∈ A.word c, 0 < i := fun i g => (Nat.zero_le M).trans_lt (b i g)
  exact ⟨c,l,e,fun i g => b i (q.subset g),extractDynamic S O a p (t z hz) l q (by omega)⟩

theorem prove_claim_1 : claim_1 := by
  intro X _ _ _ _ T S D O s hs F W ow hw
  let U := fun u : ↥W => u.val
  have cov : Set.univ ⊆ ⋃ u, U u := by
    intro x hx
    obtain ⟨u,t,w⟩ := Set.mem_sUnion.mp (show x ∈ ⋃₀ W by rw [hw];exact hx)
    exact Set.mem_iUnion.mpr ⟨⟨u,t⟩,w⟩
  obtain ⟨K,h⟩ := isCompact_univ.elim_finite_subcover U (fun u => ow _ u.property) cov
  let V := fun i : ↥K => U i.val
  have o : ∀ i, IsOpen (V i) := fun i => ow _ i.val.property
  have cover : ∀ x, ∃ i, x ∈ V i := by
    intro x
    obtain ⟨u,t,w⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ x))
    exact ⟨⟨u,t⟩,w⟩
  let G := fun i => {l : List ℕ | l.length=s ∧ (∀ j ∈ l, 0 < j) ∧ dynamic F T (V i) l}
  by_contra no
  have fin : ∀ i, (G i).Finite := by
    intro i
    by_contra b
    exact no ⟨V i,i.val.property,b⟩
  obtain ⟨M,b⟩ := ((Set.finite_iUnion fin).image List.prod).bddAbove
  obtain ⟨c,l,e,p,d⟩ := largeTuple S D O o cover F s M
  have pos : ∀ i ∈ l, 0 < i := fun i t => (Nat.zero_le M).trans_lt (p i t)
  have u : l.prod ≤ M := b ⟨l,Set.mem_iUnion.mpr ⟨c,e,pos,d⟩,rfl⟩
  cases l with
  | nil => simp at e;omega
  | cons a t =>
    have v : 0 < t.prod := List.prod_pos fun j m => pos j (List.mem_cons_of_mem _ m)
    rw [List.prod_cons] at u
    exact (p _ (List.mem_cons_self)).not_ge ((Nat.le_mul_of_pos_right _ v).trans u)

end Audit.A10322
