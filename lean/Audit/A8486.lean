import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8486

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
def starts (F : Family) (C : Set ℤ) (x : ℤ) (L : List ℕ) :=
  ∀ (v : List ℕ) (n : ℕ), v++[n] <+: L → ∀ g ∈ F (v.length+1), x+(g v).u n ∈ C

def pattern (F : Family) (C : Set ℤ) : ℤ → List ℕ → Prop
  | x,[] => x ∈ C
  | x,y::l => starts F C x (y::l) ∧ pattern F C (x*y) l

abbrev Colour (k : ℕ) := ℤ → Fin k
def part (f : Colour k) (c : Fin k) : Set ℤ := {x | 0 < x ∧ f x=c}
def claim_1 : Prop := ∀ s : ℕ, 0 < s → ∀ F : Family, ∀ k : ℕ, 0 < k → ∀ f : Colour k,
  ∃ c, {t : ℤ × List ℕ | 0 < t.1 ∧ t.2.length=s ∧ (∀ i ∈ t.2, 0 < i) ∧
     pattern F (part f c) t.1 t.2}.Infinite
def claim_2 : Prop := ∀ k : ℕ, 0 < k → ∀ f : Colour k, ∃ c,
  {t : ℤ × ℤ | t.1 ∈ part f c ∧ 0 < t.2 ∧ t.1*t.2 ∈ part f c ∧ t.1+t.2 ∈ part f c}.Infinite

def claim_3 : Prop := ∀ m : ℕ, 0 < m → ∀ a : Fin m → ℤ,
  (∀ i, a i ≠ 0) → ∑ i, a i=0 → ∀ k : ℕ, 0 < k → ∀ f : Colour k,
  ∃ (x : ℤ) (y : Fin m → ℤ), 0 < x ∧ (∀ i, 0 < y i ∧ f (y i)=f x ∧ y i ≠ x) ∧
    Function.Injective y ∧ (∑ i, a i*y i^2)=x
def claim_4 : Prop := ∀ k : ℕ, 0 < k → ∀ f : Colour k, ∃ a b c : ℤ,
  0 < a ∧ 0 < b ∧ 0 < c ∧ a^2-b^2=c ∧ f a=f b ∧ f a=f c

variable {R : Type} [CommRing R]
def thick (T : Set R) := ∀ A : Finset R, ∃ x : R, ∀ a ∈ A, x+a ∈ T
def piece (T : Set R) := ∃ K : Finset R, thick {x | ∃ t ∈ K, x+t ∈ T}
def claim_5 : Prop := ∀ E : Set ℤ, (∀ z ∈ E, 0 < z) → ∀ a b : ℤ, 0 < a →
  (piece E ↔ piece {z | 0 < z ∧ ∃ x ∈ E, a*x+b=z})
def claim_6 : Prop := ∀ E : Set ℤ, (∀ z ∈ E, 0 < z) → piece E → ∀ k : ℕ,
  ∀ A : Fin k → Set ℤ, (⋃ i, A i)=E → Pairwise (fun i j => Disjoint (A i) (A j)) →
  ∃ i, piece (A i)

def claim_10 : Prop := ∀ F : Finset (Polynomial ℤ), (∀ p ∈ F, p.eval 0=0) →
  ∀ k : ℕ, 0 < k → ∀ f : Colour k, ∃ (x : ℤ) (y : ℕ), 0 < x ∧ 0 < y ∧
    ∃ c, ∀ p ∈ F, x+p.eval (y:ℤ) ∈ part f c
def claim_12 : Prop := ∀ E : Set ℤ, (∀ z ∈ E, 0 < z) → piece E →
  ∀ F : Finset ℕ, (∀ i ∈ F, 0 < i) →
    ∃ n : ℕ, 0 < n ∧ piece {x | x ∈ E ∧ ∀ m ∈ F, x+(m:ℤ)*n ∈ E}
def claim_13 : Prop := ∀ F : Finset (Polynomial ℤ), F.Nonempty → (∀ p ∈ F, p.eval 0=0) →
  ∀ k : ℕ, 0 < k → ∀ f : Colour k, ∃ (x : ℤ) (y : ℕ), 0 < x ∧ 0 < y ∧
    ∀ p ∈ F, x+p.eval (y:ℤ) ∈ part f (f (x*y))
def claim_14 : Prop := ∀ s : ℕ, 0 < s → ∀ k : ℕ, 0 < k → ∀ f : Colour k,
  ∃ (x : ℤ) (L : List ℕ) (c : Fin k), L.length=s ∧ 0 < x ∧ (∀ i ∈ L, 0 < i) ∧
    ∀ u v, L=u++v → x*u.prod ∈ part f c ∧
      ∀ t : List ℕ, t <+: v → t ≠ [] → x*u.prod+t.prod ∈ part f c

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

theorem thickPiece (h : thick E) : piece E := by
  refine ⟨{0},fun F => ?_⟩
  obtain ⟨x,t⟩ := h F
  exact ⟨x,fun i m => ⟨0,mem_singleton_self _,by simpa using t i m⟩⟩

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

theorem prove_claim_6 : claim_6 := by
  intro E _ h k A u _
  obtain ⟨i,_,v⟩ := splitPiece univ A h (fun x d => by
    obtain ⟨j,b⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ j, A j from u.symm ▸ d)
    exact ⟨j,mem_univ _,b⟩)
  exact ⟨i,v⟩

def finiteIndex (a : R) := ∃ K : Finset R, ∀ x, ∃ y, x-a*y ∈ K

theorem imagePiece {a b : R} (p : piece E) (h : finiteIndex a) :
    piece ((fun x => a*x+b) '' E) := by
  obtain ⟨K,k⟩ := h
  obtain ⟨F,f⟩ := p
  choose y t using k
  refine ⟨(K ×ˢ F).image fun z => a*z.2+b-z.1,fun S => ?_⟩
  obtain ⟨x,u⟩ := f (S.image y)
  refine ⟨a*x,fun i w => ?_⟩
  obtain ⟨z,m,v⟩ := u (y i) (mem_image_of_mem _ w)
  refine ⟨_,mem_image.mpr ⟨(i-a*y i,z),mem_product.mpr ⟨t i,m⟩,rfl⟩,_,v,?_⟩
  dsimp
  ring

theorem indexInt {a : ℤ} (p : 0 < a) : finiteIndex a := by
  refine ⟨Ico 0 a,fun x => ⟨x/a,?_⟩⟩
  rw [←Int.emod_def]
  exact mem_Ico.mpr ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩

theorem unboundedPiece {E : Set ℤ} (h : piece E) (b : ℤ) (low : ∀ x ∈ E, b ≤ x)
    (M : ℤ) : ∃ x ∈ E, M < x := by
  obtain ⟨K,v⟩ := h
  obtain ⟨r,t⟩ := K.finite_toSet.bddAbove
  obtain ⟨s,w⟩ := K.finite_toSet.bddBelow
  obtain ⟨x,q⟩ := v {0,M-b+r-s+1}
  obtain ⟨i,m,z⟩ := q 0 (by simp)
  obtain ⟨j,d,u⟩ := q (M-b+r-s+1) (by simp)
  have := low _ z
  have t0 : i ≤ r := t m
  have w0 : s ≤ j := w d
  exact ⟨_,u,by omega⟩

theorem prove_claim_5 : claim_5 := by
  intro E he a b p
  constructor
  · intro h
    let G := (fun x => a*x+b) '' E
    have v : piece G := imagePiece h (indexInt p)
    have l : ∀ x ∈ G, b ≤ x := by
      rintro _ ⟨y,m,rfl⟩
      exact le_add_of_nonneg_left (mul_pos p (he _ m)).le
    have u : piece ((G ∩ Set.Ioi 0) ∪ (G ∩ Set.Iic 0)) := by
      apply pieceMono v
      exact fun x h => (lt_or_ge 0 x).imp (fun q => ⟨h,q⟩) (fun q => ⟨h,q⟩)
    rcases pieceUnion u with d|d
    · exact pieceMono d (fun _ z => ⟨z.2,z.1⟩)
    obtain ⟨x,t,k⟩ := unboundedPiece d b (fun x g => l x g.1) 0
    exact (not_lt.mpr t.2 k).elim
  rintro ⟨K,t⟩
  obtain ⟨F,g⟩ := indexInt p
  refine ⟨(F ×ˢ K).image fun z => (z.1+z.2-b)/a,fun S => ?_⟩
  obtain ⟨x,d⟩ := t (S.image (fun i => a*i))
  obtain ⟨y,v⟩ := g x
  refine ⟨y,fun i w => ?_⟩
  obtain ⟨l,k,_,z,h,e⟩ := d (a*i) (mem_image_of_mem _ w)
  refine ⟨_,mem_image.mpr ⟨(x-a*y,l),mem_product.mpr ⟨v,k⟩,rfl⟩,?_⟩
  dsimp
  have q : x-a*y+l-b=a*(z-(y+i)) := by linear_combination -e
  rw [q,Int.mul_ediv_cancel_left _ p.ne',add_sub_cancel]
  exact h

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

noncomputable def integerPoly (p : Polynomial ℤ) (h : p.eval 0=0) : Curve where
  p := p.map (Int.castRingHom ℚ)
  u n := p.eval (n:ℤ)
  zero := by simpa using h
  spec := by
    intro i
    simp

noncomputable def shear (c : Curve) (a : ℤ) (m : ℕ) : Curve where
  p := C (a:ℚ)*c.p.comp (C (m:ℚ)*X)
  u i := a*c.u (m*i)
  zero := by simp [c.zero]
  spec := by
    intro i
    simp only [eval_mul,eval_C,eval_comp,eval_X,Int.cast_mul,←Nat.cast_mul,c.spec]

noncomputable def linear (m : ℤ) : Curve where
  p := C (m:ℚ)*X
  u i := m*i
  zero := by simp
  spec := by intro i;simp

theorem rays (N : ℤ) : piece (Set.Ioi N) := by
  apply thickPiece
  intro T
  obtain ⟨u,m⟩ := T.finite_toSet.bddBelow
  exact ⟨N-u+1,fun a k => show N < _ by have : u ≤ a := m k;omega⟩

theorem prove_claim_10 : claim_10 := by
  intro F p k _ f
  let P := F.attach.image fun u => integerPoly u.val (p _ u.property)
  obtain ⟨M,v⟩ := finiteBound P k
  let T := insert (0:ℤ) ((P ×ˢ Icc 1 M).image fun w => w.1.u w.2)
  obtain ⟨b,h⟩ := T.finite_toSet.bddBelow
  let x := (M:ℤ)-b+1
  obtain ⟨z,w,y,g,t⟩ := v (fun i => f (x+i))
  have pos (a) (u : a ∈ T) : 0 < x+z+a := by
    have : b ≤ a := h u
    have := (mem_Icc.mp w).1
    unfold x
    omega
  refine ⟨x+z,y,by simpa using pos 0 (mem_insert_self _ _),(mem_Icc.mp g).1,f (x+z),?_⟩
  intro a m
  have l : integerPoly a (p a m) ∈ P := mem_image.mpr ⟨⟨a,m⟩,mem_attach _ _,rfl⟩
  have d : (integerPoly a (p a m)).u y ∈ T :=
    mem_insert_of_mem (mem_image.mpr ⟨(_,y),mem_product.mpr ⟨l,g⟩,rfl⟩)
  exact ⟨pos _ d,by rw [add_assoc];exact t _ l⟩

theorem prove_claim_12 : claim_12 := by
  intro E _ p F _
  obtain ⟨n,h,w⟩ := recurPiece p (F.image (fun m : ℕ => linear m))
  exact ⟨n,h,pieceMono w (fun x u => ⟨u.1,fun m v =>
    u.2 (linear m) (mem_image_of_mem (fun m : ℕ => linear m) v)⟩)⟩

-- A colour stores a word and one factor since its most recent use.
-- All proper tails of the word carry a simultaneous condition.
def track (F : Family) (C : Set ℤ) (z : ℤ) (a : ℕ) (l : List ℕ) :=
  ∀ v : List ℕ, v <:+ l → v.length < l.length →
    ∃ x ∈ C, z=x*((v.prod*a:ℕ):ℤ) ∧ starts F C x v

variable {F : Family} {Q : Set ℤ} {a b : ℕ} {z : ℤ} {l v : List ℕ}

theorem atStart (p : track F Q z a l) (ha : 0 < a) (q : v <:+ l)
    (r : v.length < l.length) (t : ∀ j ∈ v, 0 < j)
    (x : ℤ) (u : z=x*((v.prod*a:ℕ):ℤ)) : pattern F Q x v := by
  induction v generalizing x with
  | nil =>
    obtain ⟨y,h,w,_⟩ := p [] q r
    have d : x=y := mul_right_cancel₀ (by simp [ha.ne'] : (([].prod*a:ℕ):ℤ) ≠ 0) (u.symm.trans w)
    exact d.symm ▸ (show pattern F Q y [] from h)
  | cons i v ih =>
    obtain ⟨y,_,w,e⟩ := p _ q r
    have b := List.prod_pos t
    have d : x=y := mul_right_cancel₀ (by positivity : (((i::v).prod*a:ℕ):ℤ) ≠ 0) (u.symm.trans w)
    rw [pattern,d]
    refine ⟨e,ih ((show v <:+ i::v from ⟨[i],rfl⟩).trans q)
      (by simp at r;omega) (fun j h => t _ (List.mem_cons_of_mem _ h)) _ ?_⟩
    rw [w,List.prod_cons]
    push_cast
    ring

theorem stay (p : track F Q z a l) (n : ℕ) : track F Q (z*n) (a*n) l := by
  intro v t r
  obtain ⟨x,m,e,s⟩ := p v t r
  exact ⟨x,m,by rw [e];push_cast;ring,s⟩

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

theorem pushWord {E : Set ℤ} {d n : ℕ} (ha : 0 < a) (p : ∀ i ∈ l, 0 < i)
    (h : ∀ y ∈ E, track F Q y a l) (r : z ∈ zone E (demands F a d l) n)
    (s : z*(↑(d*n:ℕ)) ∈ Q) : track F Q (z*↑(d*n:ℕ)) 1 (l++[a*(d*n)]) := by
  intro v t w
  rcases List.eq_nil_or_concat v with rfl|⟨u,j,rfl⟩
  · refine ⟨_,s,by simp,?_⟩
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
  refine ⟨x,bx,?_,?_⟩
  · rw [zx,List.prod_append];simp;ring
  intro l' m q g b
  rcases cutEnd q with q|⟨rfl,rfl⟩
  · exact e l' m q g b
  have i : shear (g l') (↑(l'.prod*a:ℕ)) (a*d) ∈ demands F a d l :=
    mem_biUnion.mpr ⟨l',List.mem_toFinset.mpr ((List.mem_tails _ _).mpr t),
      mem_image.mpr ⟨g,b,rfl⟩⟩
  obtain ⟨y,q,g0,_⟩ := h _ (r.2 _ i) _ t len
  have pos : 0 < l'.prod := List.prod_pos fun i m => p i (t.subset m)
  have eq : x+(g l').u (a*(d*n))=y := by
    apply mul_right_cancel₀ (by positivity : ((l'.prod*a:ℕ):ℤ) ≠ 0)
    rw [←g0,zx]
    simp only [shear,Nat.mul_assoc]
    ring
  exact eq.symm ▸ q

structure State (k : ℕ) where
  word : Fin k → List ℕ
  delay : Fin k → ℕ
  pool : Set ℤ
def ready (F : Family) (f : Colour k) (M : ℕ) (B : State k) :=
  piece B.pool ∧ (∀ x ∈ B.pool, 0 < x) ∧
  ∀ c, 0 < B.delay c ∧ (∀ i ∈ B.word c, M < i) ∧
    ∀ x ∈ B.pool, track F (part f c) x (B.delay c) (B.word c)

noncomputable def score (B : State k) := ∑ c, (B.word c).length
theorem nextState {B : State k} {M : ℕ} {f : Colour k} (u : ready F f M B) :
    ∃ A, ready F f M A ∧ score A=score B+1 := by
  let d := M+1
  let goals := fun c => demands F (B.delay c) d (B.word c)
  obtain ⟨n,p,v⟩ := recurPiece u.1 (univ.biUnion goals)
  let E := zone B.pool (univ.biUnion goals) n
  let m := d*n
  have l : M < m := Nat.le_mul_of_pos_right _ p
  have h : (0:ℤ) < m := by exact_mod_cast (by omega : 0 < m)
  let Y := (fun x : ℤ => x*(m:ℤ)) '' E
  have g : piece Y := by
    convert imagePiece (b:=0) v (indexInt h) using 1
    simp [Y,E,mul_comm]
  have pos : ∀ z ∈ Y, 0 < z := by
    rintro _ ⟨x,t,rfl⟩
    exact mul_pos (u.2.1 _ t.1) h
  let Z c := {z ∈ Y | f z=c}
  obtain ⟨c,_,b⟩ := splitPiece univ Z g fun x t => ⟨f x,mem_univ _,t,rfl⟩
  let A : State k := ⟨fun i => if i=c then B.word i ++ [B.delay i*m] else B.word i,
    fun i => if i=c then 1 else B.delay i*m,Z c⟩
  refine ⟨A,⟨b,fun z w => pos z w.1,?_⟩,?_⟩
  · intro i
    obtain ⟨a,j,r⟩ := u.2.2 i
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
      have q : x ∈ zone B.pool (goals c) n :=
        ⟨t.1,fun g e => t.2 g (mem_biUnion.mpr ⟨c,mem_univ _,e⟩)⟩
      exact pushWord a (fun y w => lt_of_le_of_lt (Nat.zero_le _) (j y w)) r q
        ⟨mul_pos (u.2.1 x t.1) h,s⟩
    simp only [A,ite_eq_right eq]
    exact ⟨Nat.mul_pos a (by omega),j,by rintro _ ⟨⟨x,t,rfl⟩,_⟩; exact stay (r _ t.1) m⟩
  unfold score
  have e (i) : (A.word i).length=(B.word i).length+(if i=c then 1 else 0) := by
    by_cases t : i=c <;> simp [A,t]
  simp [e,sum_add_distrib]

theorem build (F : Family) (f : Colour k) (M i : ℕ) :
    ∃ A, ready F f M A ∧ score A=i := by
  induction i with
  | zero =>
    let A : State k := ⟨fun _ => [],fun _ => 1,Set.Ioi 0⟩
    refine ⟨A,⟨rays 0,fun _ h => h,?_⟩,by simp [score,A]⟩
    intro c
    refine ⟨one_pos,by simp [A],?_⟩
    intro x _ l _ h
    simp [A] at h
  | succ i ih =>
    obtain ⟨A,u,e⟩ := ih
    obtain ⟨B,v,w⟩ := nextState u
    exact ⟨B,v,by omega⟩

theorem many (F : Family) (f : Colour k) (s M : ℕ) :
    ∃ c, ∃ l : List ℕ, l.length=s ∧ (∀ i ∈ l, M < i) ∧
      ∀ T : ℤ, ∃ x, T < x ∧ x ∈ part f c ∧ pattern F (part f c) x l := by
  obtain ⟨A,u,w⟩ := build F f M (k*s+1)
  have large : ∃ c, s < (A.word c).length := by
    by_contra! b
    have v : score A ≤ ∑ _ : Fin k, s := sum_le_sum fun c _ => b c
    rw [w] at v
    simp at v
  obtain ⟨c,m⟩ := large
  let l := (A.word c).drop ((A.word c).length-s)
  have e : l.length=s := by unfold l;rw [List.length_drop];omega
  have q : l <:+ A.word c := List.drop_suffix _ _
  obtain ⟨a,b,t⟩ := u.2.2 c
  have p (i) (g : i ∈ l) := b i (q.subset g)
  have j : ∀ i ∈ l, 0 < i := fun i g => (Nat.zero_le M).trans_lt (p i g)
  have d : 0 < l.prod := List.prod_pos j
  refine ⟨c,l,e,p,fun T => ?_⟩
  obtain ⟨z,g,y⟩ := unboundedPiece u.1 0 (fun x h => (u.2.1 x h).le) (T*↑(l.prod*A.delay c:ℕ))
  obtain ⟨x,i,h,_⟩ := t _ g _ q (by omega)
  rw [h] at y
  exact ⟨x,lt_of_mul_lt_mul_right y (by positivity),i,
    atStart (t _ g) a q (by omega) j _ h⟩

theorem infinitely {α : Type} (T : Set α) (f : α → ℤ)
    (h : ∀ M : ℤ, ∃ t ∈ T, M < f t) : T.Infinite := by
  intro g
  obtain ⟨u,e⟩ := (g.image f).bddAbove
  obtain ⟨t,w,v⟩ := h u
  exact v.not_ge (e ⟨t,w,rfl⟩)

theorem prove_claim_1 : claim_1 := by
  intro s _ F k _ f
  obtain ⟨c,l,e,p,v⟩ := many F f s 0
  refine ⟨c,infinitely _ Prod.fst ?_⟩
  intro M
  obtain ⟨x,b,h,t⟩ := v M
  exact ⟨(x,l),⟨h.1,e,p,t⟩,b⟩

theorem oneSlot (f : Colour k) (P : Curves) (M : ℕ) :
    ∃ c, ∃ y : ℕ, M < y ∧ ∀ T : ℤ, ∃ x, T < x ∧ x ∈ part f c ∧
      x*y ∈ part f c ∧ ∀ q ∈ P, x+q.u y ∈ part f c := by
  let F : Family := fun _ => P.image fun q _ => q
  obtain ⟨c,l,e,p,v⟩ := many F f 1 M
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp e
  refine ⟨c,y,p y (by simp),fun u => ?_⟩
  obtain ⟨x,b,w,h⟩ := v u
  rw [pattern,pattern] at h
  exact ⟨x,b,w,h.2,fun q z => h.1 [] y (by simp) _ (mem_image.mpr ⟨q,z,rfl⟩)⟩

theorem prove_claim_2 : claim_2 := by
  intro k _ f
  obtain ⟨c,y,p,u⟩ := oneSlot f {linear 1} 0
  refine ⟨c,infinitely _ Prod.fst ?_⟩
  intro M
  obtain ⟨x,b,w,z,v⟩ := u M
  have t := v (linear 1) (mem_singleton_self _)
  exact ⟨(x,y),⟨w,by dsimp;exact_mod_cast p,z,by simpa [linear] using t⟩,b⟩

theorem prove_claim_13 : claim_13 := by
  intro F _ h k _ f
  obtain ⟨c,y,p,u⟩ := oneSlot f (F.attach.image fun q : ↥F => integerPoly q.val (h q.val q.property)) 0
  obtain ⟨x,b,w,z,v⟩ := u 0
  refine ⟨x,y,b,p,?_⟩
  rw [z.2]
  exact fun q t => v (integerPoly q (h _ t)) (mem_image.mpr ⟨⟨q,t⟩,mem_attach _ _,rfl⟩)

noncomputable def plainFamily : Family := fun _ =>
  {fun _ => linear 0, fun l => linear l.prod}

theorem plainDecomp {x} {w : List ℕ} (t : pattern plainFamily Q x l) (e : l=v++w) :
    pattern plainFamily Q (x*v.prod) w := by
  subst l
  induction v generalizing x with
  | nil => simpa
  | cons j v ih =>
    change pattern plainFamily Q x (j::(v++w)) at t
    rw [pattern] at t
    rw [List.prod_cons,Nat.cast_mul,←mul_assoc]
    exact ih t.2

theorem prove_claim_14 : claim_14 := by
  intro s _ k _ f
  obtain ⟨c,L,e,p,v⟩ := many plainFamily f s 0
  obtain ⟨x,b,_,h⟩ := v 0
  refine ⟨x,L,c,e,b,p,?_⟩
  intro u z d
  have g := plainDecomp h d
  cases z with
  | nil => exact ⟨g,fun _ t n => (n (by simpa using t)).elim⟩
  | cons i z =>
    rw [pattern] at g
    refine ⟨?_,?_⟩
    · have t := g.1 [] i ⟨z,rfl⟩ (fun _ => linear 0) (by simp [plainFamily])
      simpa [linear] using t
    intro w a b
    obtain rfl|⟨l,j,rfl⟩ := List.eq_nil_or_concat w
    · contradiction
    rw [List.concat_eq_append] at a ⊢
    have t := g.1 l j a (fun l => linear l.prod) (by simp [plainFamily])
    simpa [linear] using t

variable {m : ℕ}
theorem weighted (p : 0 < m) (a : Fin m → ℤ) (h : ∀ i, a i ≠ 0) :
    ∃ t : Fin m → ℤ, Function.Injective t ∧ ∑ i, a i*t i ≠ 0 := by
  let x : Fin m := ⟨0,p⟩
  by_cases e : (∑ i, a i*i.val)=0
  · let t := fun i : Fin m => (i.val:ℤ)-(if i=x then 1 else 0)
    refine ⟨t,?_,?_⟩
    · intro i j b
      apply Fin.ext
      have : x.val=0 := rfl
      unfold t at b
      split at b <;> split at b <;> omega
    simp [t,mul_sub,mul_ite,sum_sub_distrib,e,h]
  exact ⟨fun i => i.val,fun i j g => Fin.ext (by dsimp only at g;exact_mod_cast g),e⟩

theorem slopes (p : 0 < m) (a : Fin m → ℤ) (h : ∀ i, a i ≠ 0) (w : ∑ i, a i=0) :
    ∃ b : ℤ, 0 < b ∧ ∃ t : Fin m → ℤ, Function.Injective t ∧
      ∀ x y : ℤ, (∑ i, a i*(x+t i*y)^2)=b*x*y := by
  obtain ⟨u,d,e⟩ := weighted p a h
  let A := ∑ i, a i*u i
  let B := ∑ i, a i*u i^2
  have n : A ≠ 0 := e
  refine ⟨4*A^2,by positivity,fun i => 2*A*u i-B,?_,?_⟩
  · intro i j l
    exact d (mul_left_cancel₀ (by positivity : (2:ℤ)*A ≠ 0) (sub_left_inj.mp l))
  intro x y
  have step (i) : a i * (x+(2*A*u i-B)*y)^2=
      a i*(x-B*y)^2 + (a i*u i)*(4*A*y*(x-B*y)) + (a i*u i^2)*(4*A^2*y^2) := by ring
  dsimp only
  simp only [step,sum_add_distrib,←sum_mul,w]
  change 0*_+A*_+B*_=_
  ring

theorem align (b : ℤ) (u : 0 < b) (t : Fin m → ℤ) (f : Colour k) :
    ∃ (X Y : ℤ), 0 < X ∧ 0 < Y ∧
    ∀ i, 0 < X+t i*Y ∧ f (X+t i*Y)=f (b*X*Y) ∧ X+t i*Y < b*X*Y := by
  let E := Fintype.equivFin (Fin b.toNat × Fin k)
  let g : Colour (Fintype.card (Fin b.toNat × Fin k)) := fun x =>
    E (⟨(x%b).toNat,by have := Int.emod_lt_of_pos x u;omega⟩,f (x/b))
  let P := insert (linear 1) (univ.image fun i => linear (t i))
  obtain ⟨c,y,p,q⟩ := oneSlot g P 1
  have v : (1:ℤ) < y := by exact_mod_cast p
  obtain ⟨M,h⟩ := (Set.finite_range fun i => t i*(y:ℤ)).bddAbove
  obtain ⟨x,j,w,r,z⟩ := q M
  have moduli {a : ℤ} (e : a ∈ part g c) : a%b=x%b ∧ f (a/b)=f (x/b) := by
    have eq := Prod.mk.inj (E.injective (e.2.trans w.2.symm))
    have l : (a%b).toNat=(x%b).toNat := congrArg Fin.val eq.1
    exact ⟨by have := Int.emod_nonneg a u.ne';have := Int.emod_nonneg x u.ne';omega,eq.2⟩
  have y0 : b ∣ (y:ℤ) := by
    have l : (x+y)%b=x%b := (moduli (by simpa [linear] using z _ (mem_insert_self _ _))).1
    apply Int.dvd_of_emod_eq_zero
    rw [show (y:ℤ)=x+y-x by ring,Int.sub_emod,l,sub_self,Int.zero_emod]
  have x0 : b ∣ x := by
    apply Int.dvd_of_emod_eq_zero
    rw [←(moduli r).1,Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right y0 _)]
  obtain ⟨X,s⟩ := x0
  obtain ⟨Y,d⟩ := y0
  have Xp : 0 < X := pos_of_mul_pos_right (s ▸ w.1) u.le
  have Yp : 0 < Y := pos_of_mul_pos_right (d ▸ (show (0:ℤ)<y by omega)) u.le
  refine ⟨X,Y,Xp,Yp,fun i => ?_⟩
  have e : x+t i*y ∈ part g c :=
    z _ (mem_insert_of_mem (mem_image_of_mem (fun j => linear (t j)) (mem_univ i)))
  have a : x+t i*y=b*(X+t i*Y) := by rw [s,d];ring
  have l : x*y=b*(b*X*Y) := by rw [s,d];ring
  have eq := (moduli e).2.trans (moduli r).2.symm
  rw [a,l,Int.mul_ediv_cancel_left _ u.ne',Int.mul_ediv_cancel_left _ u.ne'] at eq
  refine ⟨pos_of_mul_pos_right (a ▸ e.1) u.le,eq,?_⟩
  apply lt_of_mul_lt_mul_left _ u.le
  rw [←a,←l]
  have q : t i*y ≤ M := h ⟨_,rfl⟩
  nlinarith [w.1]

theorem prove_claim_3 : claim_3 := by
  intro m p a h w k _ f
  obtain ⟨b,u,t,j,d⟩ := slopes p a h w
  obtain ⟨X,Y,z,r,q⟩ := align b u t f
  refine ⟨b*X*Y,fun i => X+t i*Y,by positivity,fun i => ⟨(q i).1,(q i).2.1,
    (q i).2.2.ne⟩,?_,d X Y⟩
  intro i l e
  exact j (mul_right_cancel₀ r.ne' (add_left_cancel e))

theorem prove_claim_4 : claim_4 := by
  intro k p f
  obtain ⟨x,y,h,w,_,t⟩ := prove_claim_3 2 (by decide) ![1,-1] (by intro i;fin_cases i <;> decide)
    (by simp [Fin.sum_univ_two]) k p f
  refine ⟨y 0,y 1,x,(w 0).1,(w 1).1,h,?_,(w 0).2.1.trans (w 1).2.1.symm,(w 0).2.1⟩
  simpa [Fin.sum_univ_two,sub_eq_add_neg] using t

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

def dynamic (F : Family) (T : Action ℤ X₀) (U : Set X₀) (l : List ℕ) :=
  ∃ z ∈ U, ∀ v : List ℕ, v <:+ l → ∀ (w : List ℕ) (n : ℕ), w++[n] <+: v →
    ∀ g ∈ F (w.length+1), ∃ y ∈ U, T (v.prod:ℤ) 0 (T 1 ((g w).u n) y)=z
def claim_7 : Prop := ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] (T : Action ℤ X), system posSlope T → manyMin T → openEmb posSlope T →
    ∀ s : ℕ, 0 < s → ∀ (F : Family) (W : Set (Set X)), (∀ U ∈ W, IsOpen U) → ⋃₀ W=Set.univ →
      ∃ U ∈ W, {l : List ℕ | l.length=s ∧ (∀ i ∈ l, 0 < i) ∧ dynamic F T U l}.Infinite

def correspondence (S : Set R) (P : R → Prop) :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (_ : Nonempty X)
      (T : Action R X), system P T ∧ manyMin T ∧ openEmb P T ∧
    ∀ k : ℕ, 0 < k → ∀ f : R → Fin k, ∃ U : Fin k → Set X,
      (∀ j, IsOpen (U j)) ∧ (∀ x, ∃ j, x ∈ U j) ∧
      ∀ (A : Finset (R × R)), (∀ g ∈ A, P g.1) → ∀ j,
        (∃ x, ∀ g ∈ A, x ∈ T g.1 g.2 '' U j) →
        ∃ x ∈ S, ∀ g ∈ A, ∃ y ∈ S, f y=j ∧ g.1*y+g.2=x
def claim_8 : Prop := correspondence (Set.Ioi (0:ℤ)) posSlope

-- The remainder of positive integers as ultrafilters on the integers
-- containing every positive tail.
def north : Set (Ultrafilter ℤ) := {p | ∀ b : ℤ, Set.Ioi b ∈ p}
def claim_9 : Prop := ∃ T : Action ℤ ↥north, system posSlope T ∧ openEmb posSlope T ∧
  ∀ a b, 0 < a → ∀ p : ↥north, ∀ E : Set ℤ,
    E ∈ (T a b p).val ↔ {z | a*z+b ∈ E} ∈ p.val

def claim_11 : Prop := ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : Action ℤ X), system posSlope T → manyMin T →
    ∀ P : Finset (Polynomial ℚ), (∀ p ∈ P, p.eval 0=0) →
    ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ n : ℕ, 0 < n ∧ ∃ x, ∀ p ∈ P, ∃ z : ℤ,
        p.eval (n:ℚ)=z ∧ x ∈ T 1 z '' U

-- Finite index for nonzero principal ideals suffices, since every
-- nonzero ideal contains such an ideal.
def lid (R : Type) [CommRing R] := ∀ a : R, a ≠ 0 → finiteIndex a
def claim_15 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R], lid R →
  correspondence (Set.univ : Set R) (fun a => a ≠ 0)
def claim_16 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R], lid R →
  ∀ B : Set R, piece B → ∀ a : R, a ≠ 0 → piece ((fun x => a*x) '' B)

abbrev RFam (R : Type) [CommRing R] := ℕ → Finset (List R → Polynomial R)
def ringPattern (F : RFam R) (Q : Set R) : R → List R → Prop
  | x,[] => x ∈ Q
  | x,y::l =>
    (∀ (v : List R) (n : R), v++[n] <+: y::l →
      ∀ g ∈ F (v.length+1), x+n*(g v).eval n ∈ Q) ∧ ringPattern F Q (x*y) l
def claim_17 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R], lid R →
  ∀ s : ℕ, 0 < s → ∀ (F : RFam R) (k : ℕ), 0 < k → ∀ f : R → Fin k,
    ∃ c, {t : R × (Fin s → R) | ringPattern F {x | f x=c} t.1 (List.ofFn t.2)}.Infinite

theorem prove_claim_16 : claim_16 := by
  intro R _ _ h E e a n
  simpa using (imagePiece (b:=0) e (h a n))
theorem refute_claim_17 : ¬claim_17 := by
  intro h
  have t : lid (ZMod 2) := fun _ _ => ⟨univ,fun _ => ⟨0,mem_univ _⟩⟩
  obtain ⟨_,i⟩ := h (ZMod 2) t 1 (by decide) (fun _ => ∅) 1 (by decide) (fun _ => 0)
  exact i (Set.toFinite _)

abbrev UF (R : Type) := Ultrafilter R
def affine (a b : R) := fun x => a*x+b
def up (a b : R) (p : UF R) := p.map (affine a b)
def region {A : Type} (s : Set A) := {p : UF A | s ∈ p}
theorem upCont (a b : R) : Continuous (up a b) := by
  apply ultrafilterBasis_is_basis.continuous_iff.mpr
  rintro _ ⟨s,rfl⟩
  exact ultrafilter_isOpen_basic ((affine a b) ⁻¹' s)

theorem upOpen (a b : R) : IsOpenMap (up a b) := by
  apply ultrafilterBasis_is_basis.isOpenMap_iff.mpr
  rintro _ ⟨s,rfl⟩
  have e : up a b '' region s=region (affine a b '' s) := by
    ext q
    constructor
    · rintro ⟨p,w,rfl⟩
      exact mem_of_superset (show s ∈ p from w) (Set.subset_preimage_image _ _)
    exact fun m => ⟨_,Ultrafilter.ofComapInfPrincipal_mem m,Ultrafilter.ofComapInfPrincipal_eq_of_map m⟩
  exact e.symm ▸ (show IsOpen (region (affine a b '' s)) from ultrafilter_isOpen_basic _)

theorem upComp (a b c d : R) (x : UF R) :
    up a b (up c d x)=up (a*c) (a*d+b) x := by
  unfold up
  rw [Ultrafilter.map_map]
  congr 1
  funext i
  simp [affine];ring

variable [IsDomain R]
theorem actionOn {S : Set (UF R)} {P : R → Prop}
    (h : ∀ a, P a → a ≠ 0) (m : ∀ a c, P a → P c → P (a*c))
    (g : ∀ a b, P a → ∀ x, up a b x ∈ S ↔ x ∈ S) :
    ∃ T : Action R ↥S, system P T ∧ openEmb P T ∧
      ∀ a b, P a → ∀ x, (T a b x).val=up a b x.val := by
  let T : Action R ↥S := fun a b x =>
    if t : P a then ⟨up a b x.val,(g a b t _).mpr x.property⟩ else x
  have v (a b) (t : P a) (x : ↥S) : (T a b x).val=up a b x.val := by simp [T,t]
  refine ⟨T,⟨?_,?_⟩,?_,v⟩
  · intro a b t
    apply continuous_induced_rng.mpr
    exact (show (Subtype.val ∘ T a b)=up a b ∘ Subtype.val from funext (v a b t)).symm ▸
      ((upCont a b).comp continuous_subtype_val)
  · intro a b c d u w x
    apply Subtype.ext
    rw [v a b u,v c d w,v _ _ (m a c u w),upComp]
  intro a b t
  constructor
  · intro O o
    obtain ⟨V,u,rfl⟩ := isOpen_induced_iff.mp o
    have e : T a b '' (Subtype.val ⁻¹' V)=Subtype.val ⁻¹' (up a b '' V) := by
      ext x
      constructor
      · rintro ⟨y,p,rfl⟩
        exact ⟨_,p,(v a b t y).symm⟩
      rintro ⟨y,p,q⟩
      have r : y ∈ S := (g a b t y).mp (q.symm ▸ x.property)
      exact ⟨⟨y,r⟩,p,Subtype.ext ((v a b t _).trans q)⟩
    rw [e]
    exact (upOpen a b _ u).preimage continuous_subtype_val
  intro x y e
  have r := congrArg Subtype.val e
  rw [v _ _ t,v _ _ t] at r
  have i : Function.Injective (affine a b) := fun _ _ u => mul_left_cancel₀ (h a t) (add_right_cancel u)
  exact Subtype.ext (Ultrafilter.coe_injective (Filter.map_injective i (congrArg Ultrafilter.toFilter r)))

theorem northIff (a b : ℤ) (p : 0 < a) (u : UF ℤ) : up a b u ∈ north ↔ u ∈ north := by
  constructor
  · intro h d
    have t : {x | a*d+b < a*x+b} ∈ u := h (a*d+b)
    exact mem_of_superset t fun x y => lt_of_mul_lt_mul_left (lt_of_add_lt_add_right y) p.le
  intro h d
  change {x | d < a*x+b} ∈ u
  exact mem_of_superset (h (max 0 (d-b))) fun x y => by
    change max 0 (d-b) < x at y
    change d < a*x+b
    nlinarith [le_max_left 0 (d-b),le_max_right 0 (d-b)]

theorem prove_claim_9 : claim_9 := by
  obtain ⟨T,s,o,v⟩ := actionOn (S:=north) (P:=posSlope) (fun _ h => ne_of_gt h)
    (fun _ _ p q => mul_pos p q) northIff
  exact ⟨T,s,o,fun a b p x E => by rw [v a b p];rfl⟩

def regularU (p : UF R) := ∀ E ∈ p, piece E
omit [IsDomain R] in
theorem closedU : IsClosed {p : UF R | regularU p} := by
  unfold regularU
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun E => ?_
  by_cases h : piece E
  · simp [h]
  simpa [h,Set.compl_ofPred] using (ultrafilter_isOpen_basic E).isClosed_compl

theorem pullPiece {a : R} (n : a ≠ 0) (d : finiteIndex a) (b : R)
    {E : Set R} (h : piece (affine a b '' E)) : piece E := by
  obtain ⟨K,t⟩ := h
  obtain ⟨F,g⟩ := d
  let v := Function.invFun (fun x => a*x)
  have left : ∀ x, v (a*x)=x :=
    Function.leftInverse_invFun (fun _ _ h => mul_left_cancel₀ n h)
  refine ⟨(F ×ˢ K).image fun z => v (z.1+z.2-b),fun S => ?_⟩
  obtain ⟨x,l⟩ := t (S.image (fun i => a*i))
  obtain ⟨y,w⟩ := g x
  refine ⟨y,fun i u => ?_⟩
  obtain ⟨r,m,z,p,e⟩ := l (a*i) (mem_image_of_mem _ u)
  refine ⟨_,mem_image.mpr ⟨(x-a*y,r),mem_product.mpr ⟨w,m⟩,rfl⟩,?_⟩
  unfold affine at e
  have q : x-a*y+r-b=a*(z-(y+i)) := by linear_combination -e
  dsimp only
  rw [q,left,add_sub_cancel]
  exact p

theorem upGood {a : R} (n : a ≠ 0) (d : finiteIndex a) (b : R) (p : UF R) :
    regularU (up a b p) ↔ regularU p := by
  constructor
  · intro g E m
    exact pullPiece n d b (g _ (show affine a b '' E ∈ up a b p from
      Ultrafilter.mem_map.mpr (mem_of_superset m (Set.subset_preimage_image _ _))))
  intro g E m
  exact pieceMono (imagePiece (b:=b) (g _ (Ultrafilter.mem_map.mp m)) d)
    (Set.image_preimage_subset _ _)

theorem northGood {p : UF ℤ} (h : regularU p) : p ∈ north ↔ Set.Ioi 0 ∈ p := by
  refine ⟨fun g => g _,fun g t => ?_⟩
  by_contra no
  have w := h _ (inter_mem g (Ultrafilter.compl_mem_iff_notMem.mpr no))
  obtain ⟨x,e,u⟩ := unboundedPiece w 0 (fun _ q => le_of_lt q.1) t
  exact e.2 u

def flowClosed (M : Set (UF R)) :=
  M.Nonempty ∧ IsClosed M ∧ ∀ p ∈ M, ∀ t, up 1 t p ∈ M
def hull (p : UF R) := closure (Set.range fun t => up 1 t p)

omit [IsDomain R] in
theorem minFlow {S : Set (UF R)} (h : flowClosed S) :
    ∃ M ⊆ S, flowClosed M ∧ ∀ p ∈ M, hull p=M := by
  have bound (c : Set (Set (UF R))) (u : c ⊆ {M | flowClosed M})
      (v : IsChain (· ⊆ ·) c) (w : c.Nonempty) :
      ∃ m, flowClosed m ∧ ∀ s ∈ c, m ⊆ s := by
    let f := fun i : c => i.val
    have d : Directed (· ⊇ ·) f := by
      intro i j
      rcases v.total i.property j.property with t|t
      · exact ⟨i,Set.Subset.rfl,t⟩
      exact ⟨j,t,Set.Subset.rfl⟩
    have q (i : c) : flowClosed (f i) := u i.property
    let : Nonempty c := w.to_subtype
    refine ⟨⋂ i, f i,⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      f d (fun i => (q i).1) (fun i => (q i).2.1.isCompact) (fun i => (q i).2.1),
      isClosed_iInter (fun i => (q i).2.1),?_⟩,fun s a => Set.iInter_subset f ⟨s,a⟩⟩
    exact fun p a t => Set.mem_iInter.mpr fun i => (q i).2.2 _ (Set.mem_iInter.mp a i) t
  obtain ⟨M,u,m⟩ := zorn_superset_nonempty {M | flowClosed M} bound _ h
  have q : flowClosed M := m.1
  refine ⟨M,u,q,fun p a => ?_⟩
  have sub : hull p ⊆ M :=
    closure_minimal (Set.range_subset_iff.mpr (q.2.2 _ a)) q.2.1
  apply Set.Subset.antisymm sub
  refine m.2 (show flowClosed (hull p) from ⟨(Set.range_nonempty _).closure,isClosed_closure,?_⟩) sub
  intro x t j
  apply closure_minimal _ (isClosed_closure.preimage (upCont 1 j)) t
  rintro _ ⟨b,rfl⟩
  exact subset_closure ⟨b+j,by simp [upComp]⟩

omit [IsDomain R] in
theorem thickOrigin {B : Set R} (h : thick B) :
    flowClosed {p : UF R | ∀ t, B ∈ up 1 t p} := by
  let U (t : R) := up 1 t ⁻¹' region B
  have c (t) : IsClosed (U t) := (ultrafilter_isClosed_basic B).preimage (upCont 1 t)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,_,m⟩ := isCompact_univ.inter_iInter_nonempty U c (by
      intro F
      obtain ⟨x,g⟩ := h F
      refine ⟨pure x,Set.mem_univ _,Set.mem_iInter₂.mpr ?_⟩
      intro i t
      change B ∈ up 1 i (pure x)
      simp [up,affine,g i t])
    exact ⟨p,fun t => show p ∈ U t from Set.mem_iInter.mp m t⟩
  · rw [Set.ofPred_forall]
    exact isClosed_iInter c
  intro p t i j
  rw [upComp,one_mul,one_mul]
  exact t _

omit [IsDomain R] in
theorem minimalRegular {M : Set (UF R)} (h : flowClosed M)
    (d : ∀ p ∈ M, hull p=M) (p : UF R) (m : p ∈ M) : regularU p := by
  intro B b
  let U (t : R) := up 1 t ⁻¹' region B
  have c (t) : IsOpen (U t) := (ultrafilter_isOpen_basic B).preimage (upCont 1 t)
  have sub : M ⊆ ⋃ t, U t := by
    intro q w
    have e : p ∈ hull q := (d _ w).symm ▸ m
    obtain ⟨_,g,i,rfl⟩ := mem_closure_iff.mp e _ (ultrafilter_isOpen_basic B) b
    exact Set.mem_iUnion.mpr ⟨i,g⟩
  obtain ⟨K,v⟩ := h.2.1.isCompact.elim_finite_subcover U c sub
  refine ⟨K,fun A => ?_⟩
  have e : ∀ᶠ x in (p:Filter R), ∀ a ∈ A, ∃ t ∈ K, x+a+t ∈ B := by
    apply (eventually_all_finset A).mpr
    intro a _
    obtain ⟨t,w,g⟩ := Set.mem_iUnion₂.mp (v (h.2.2 _ m a))
    change (affine 1 a ⁻¹' (affine 1 t ⁻¹' B)) ∈ p at g
    exact mem_of_superset g fun x e => ⟨t,w,by simpa [affine] using e⟩
  exact e.exists

omit [IsDomain R] in
theorem meets (E : Set R) (h : piece E) :
    ∃ p : UF R, E ∈ p ∧ regularU p ∧ ∀ q ∈ hull p, hull q=hull p := by
  obtain ⟨K,t⟩ := h
  obtain ⟨M,m,u,v⟩ := minFlow (thickOrigin t)
  obtain ⟨p,b⟩ := u.1
  have e : (⋃ j ∈ (K : Set R), affine 1 j ⁻¹' E) ∈ p := by
    have w := m b 0
    change affine 1 0 ⁻¹' {x | ∃ t ∈ K, x+t ∈ E} ∈ p at w
    apply mem_of_superset w
    intro z q
    simp [affine] at q ⊢
    exact q
  obtain ⟨i,_,g⟩ := (Ultrafilter.finite_biUnion_mem_iff K.finite_toSet).mp e
  have a := u.2.2 _ b i
  refine ⟨_,g,minimalRegular u v _ a,?_⟩
  rw [v _ a]
  exact v

def domainU (S : Set R) := {p : UF R | regularU p ∧ S ∈ p}

omit [IsDomain R] in
theorem manyOn (S : Set R) (T : Action R ↥(domainU S))
    (h : ∀ b x, (T 1 b x).val=up 1 b x.val) : manyMin T := by
  have e (p : ↥(domainU S)) : orbitCl T p=Subtype.val ⁻¹' hull p.val := by
    ext a
    rw [orbitCl,closure_subtype,←Set.range_comp]
    have eq : (Subtype.val ∘ (fun t => T 1 t p))=(fun t => up 1 t p.val) := funext fun t => h t p
    rw [eq]
    rfl
  intro p
  apply mem_closure_iff.mpr
  intro U o m
  obtain ⟨V,d,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨_,⟨E,rfl⟩,b,v⟩ := ultrafilterBasis_is_basis.isOpen_iff.mp d p.val m
  obtain ⟨q,z,r,t⟩ := meets (E ∩ S) (p.property.1 _ (inter_mem b p.property.2))
  obtain ⟨q1,q2⟩ := inter_mem_iff.mp z
  let y : ↥(domainU S) := ⟨q,r,q2⟩
  refine ⟨y,v q1,?_⟩
  intro x f
  rw [e] at f
  rw [e,e,t _ f]

omit [IsDomain R] in
theorem upperCover (S : Set R) (f : R → Fin k) :
    ∃ U : Fin k → Set ↥(domainU S), (∀ j, IsOpen (U j)) ∧ (∀ x, ∃ j, x ∈ U j) ∧
      ∀ j, ∀ x ∈ U j, {y ∈ S | f y=j} ∈ x.val := by
  let B := fun j => {y ∈ S | f y=j}
  refine ⟨fun j => Subtype.val ⁻¹' region (B j),fun j =>
    (ultrafilter_isOpen_basic _).preimage continuous_subtype_val,?_,fun _ _ e => e⟩
  intro x
  have t : ⋃ j ∈ (Set.univ : Set (Fin k)), B j = S := by ext;simp [B]
  have a : (⋃ j ∈ (Set.univ : Set (Fin k)), B j) ∈ x.val := t.symm ▸ x.property.2
  obtain ⟨j,_,m⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_univ)).mp a
  exact ⟨j,m⟩

theorem generic (S : Set R) (s : piece S) (P : R → Prop)
    (n : ∀ a, P a → a ≠ 0) (m : ∀ a b, P a → P b → P (a*b))
    (o : P 1) (i : ∀ a, P a → finiteIndex a)
    (d : ∀ a b, P a → ∀ p : UF R, regularU p → (S ∈ up a b p ↔ S ∈ p)) :
    correspondence S P := by
  have eq (a b) (h : P a) (x) : up a b x ∈ domainU S ↔ x ∈ domainU S := by
    change regularU _ ∧ _ ↔ regularU _ ∧ _
    rw [upGood (n a h) (i a h)]
    exact and_congr_right fun t => d a b h x t
  obtain ⟨T,w,j,t⟩ := actionOn n m eq
  obtain ⟨p,h,r,_⟩ := meets S s
  have c : IsClosed (domainU S) := closedU.inter (ultrafilter_isClosed_basic S)
  refine ⟨↥(domainU S),inferInstance,isCompact_iff_compactSpace.mp c.isCompact,inferInstance,⟨⟨p,r,h⟩⟩,T,w,
    manyOn S T (fun b => t _ b o),j,?_⟩
  intro k _ f
  obtain ⟨U,v,l,z⟩ := upperCover S f
  refine ⟨U,v,l,?_⟩
  rintro A b j ⟨x,h⟩
  have a : ∀ᶠ y in (x.val:Filter R), ∀ g ∈ A, ∃ u ∈ S, f u=j ∧ g.1*u+g.2=y := by
    apply (eventually_all_finset A).mpr
    intro g u
    obtain ⟨y,k,q⟩ := h g u
    rw [←q,t _ _ (b _ u)]
    apply Ultrafilter.mem_map.mpr
    exact mem_of_superset (z j y k) fun i r => ⟨i,r.1,r.2,rfl⟩
  exact (Eventually.and (show ∀ᶠ y in (x.val:Filter R), y ∈ S from x.property.2) a).exists

theorem prove_claim_15 : claim_15 := by
  intro R _ _ h
  refine generic Set.univ (thickPiece (fun _ => ⟨0,fun _ _ => trivial⟩)) _
    (fun _ e => e) (fun _ _ => mul_ne_zero) one_ne_zero h ?_
  exact fun _ _ _ _ _ => iff_of_true univ_mem univ_mem

theorem prove_claim_8 : claim_8 := by
  refine generic _ (rays 0) posSlope (fun _ h => ne_of_gt h)
    (fun _ _ => mul_pos) one_pos (fun _ => indexInt) ?_
  intro a b g p h
  rw [←northGood h,←northGood ((upGood (ne_of_gt g) (indexInt g) b p).mpr h)]
  exact northIff a b g p

end Audit.A8486
