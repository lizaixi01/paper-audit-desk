import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10323

open Finset
open scoped Classical

-- A numerical semigroup is stored by the finite set A of its gaps.
abbrev Gaps := Finset ℕ
def valid (A : Gaps) : Prop :=
  0 ∉ A ∧ ∀ x y : ℕ, x ∉ A → y ∉ A → x+y ∉ A
def F (A : Gaps) := A.sup id
theorem boundedGaps {A : Gaps} {x : ℕ} (h : x ∈ A) : x ≤ F A := le_sup (f:=id) h
theorem candidates (A : Gaps) : (Icc 1 (F A+1) \ A).Nonempty :=
  ⟨F A+1,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,fun h => by have := boundedGaps h;omega⟩⟩
def m (A : Gaps) := (Icc 1 (F A+1) \ A).min' (candidates A)
def primeGen (A : Gaps) (x : ℕ) :=
  0 < x ∧ x ∉ A ∧ ∀ a b : ℕ, 0 < a → 0 < b → a ∉ A → b ∉ A → x ≠ a+b
noncomputable def eff (A : Gaps) := (Ioc (F A) (F A+m A)).filter (primeGen A)
noncomputable def h (A : Gaps) := (eff A).card
-- Filling the greatest gap gives the parent. A child's effective x exceeds
-- every gap of the parent, so only minimality there needs to be tested.
-- This description also avoids taking the maximum of a gapless parent.
def strong (A : Gaps) := A=∅ ∨ ∃ x ∈ eff A, ¬ primeGen (A.erase (F A)) x

def orderly (A : Gaps) := strong A ∧ A.card < 2*h A

-- 2g is a proved search bound for all gap sets of genus g.
noncomputable def level (g : ℕ) :=
  (Icc 1 (2*g)).powerset.filter fun A => valid A ∧ A.card=g

-- [REPAIR] IMPLICIT_GUARD: F requires nonempty gaps. Both genera in Lemma 7 are positive by positiveIndices.
noncomputable def bucket (g e : ℕ) :=
  (level g).filter fun A => A.Nonempty ∧ strong A ∧ h A=e

-- Equality of sets in ℤ, so negative translations are not truncated.
def shifted (A : Gaps) (d : ℤ) (B : Gaps) :=
  ∀ z : ℤ, (∃ i : ℕ, i ∉ B ∧ (i:ℤ)=z) ↔
    z=0 ∨ ∃ i : ℕ, 0 < i ∧ i ∉ A ∧ (i:ℤ)+d=z

-- [REPAIR] IMPLICIT_GUARD: f is a maximum (L46–47), so both gap sets must be nonempty.
-- An integer shift may send m to zero. This is allowed by the union in L386–388.
def claim_1 : Prop := ∀ (A : Gaps) (d : ℤ) (B : Gaps),
    valid A → shifted A d B → valid B → A.Nonempty → B.Nonempty →
    (F B:ℤ)=F A+d ∧ (m B:ℤ)=m A+d ∧ (B.card:ℤ)=A.card+d

-- [REPAIR] IMPLICIT_GUARD: maxima on both sides must exist for f and hence h (L46–47,129–132).
-- Keep both strict bounds. The equality of differences is written by cross-addition.
def claim_2 : Prop := ∀ (A : Gaps) (d : ℤ) (B : Gaps),
    valid A → shifted A d B → valid B → A.Nonempty → B.Nonempty →
    F A < 2*m A → F B < 2*m B →
    (strong A ↔ strong B) ∧ m A+h B=m B+h A

-- Lemma 7 is the seventh lemma environment in the source (L500–502, p. 8).
-- [REPAIR] IMPLICIT_GUARD: the two RHS indices must be counts (L495–498).
-- Equivalently e ≤ g, also the range i = g-e ≥ 0 used at L564–567.
-- Both genera are then positive, so requiring nonempty gaps in bucket is automatic.
def claim_3 : Prop := ∀ g e : ℕ, g < 2*e →
    0 ≤ 2*(g:ℤ)-2*e+1 → 0 ≤ (g:ℤ)-e+1 →
    (bucket g e).card = (bucket (2*(g:ℤ)-2*e+1).toNat ((g:ℤ)-e+1).toNat).card

-- In this example both semigroups even have f > m and nonempty parent gap sets.
-- Λ = {0,4,6} ∪ [8,∞), τ(Λ,-4) = {0,2} ∪ [4,∞).
-- m+d is zero, though m' is 2. Also g+d is 1, though g' is 2.
theorem collision : valid {1,2,3,5,7} ∧ shifted {1,2,3,5,7} (-4) {1,3} ∧ valid {1,3} := by
  refine ⟨by simp [valid]; omega,?_,by simp [valid]; omega⟩
  intro z
  simp only [mem_singleton,mem_insert]
  constructor
  · rintro ⟨i,ne,rfl⟩
    exact Or.inr ⟨i+4,by omega,by omega,by omega⟩
  rintro (rfl|⟨i,p,u,rfl⟩)
  · exact ⟨0,by omega,by simp⟩
  exact ⟨i-4,by omega,by omega⟩

theorem refute_claim_1 : ¬ claim_1 := by
  intro r
  obtain ⟨v,s,w⟩ := collision
  have t := (r {1,2,3,5,7} (-4) {1,3} v s w
    (by simp) (by simp)).2.1
  rw [show m {1,2,3,5,7}=4 by decide,show m {1,3}=2 by decide] at t
  omega

-- At L460, L(Λ) = {0,2} whereas L(Λ') = {0}.
-- The effective generators are {9,11} and {5}, so m−h is 2 and 1 respectively.
theorem generatorsA : eff {1,2,3,5,7} = {9,11} := by
  ext i
  rw [eff,mem_filter,show F {1,2,3,5,7}=7 by decide,show m {1,2,3,5,7}=4 by decide,mem_Ioc]
  simp [primeGen]
  constructor
  · rintro ⟨⟨l,t⟩,_,_,g⟩
    by_contra ne
    by_cases j : i=8
    · apply g 4 4 <;> omega
    apply g 4 6 <;> omega
  rintro (rfl|rfl) <;> norm_num <;> intros <;> omega

theorem generatorsB : eff {1,3} = {5} := by
  ext i
  rw [eff,mem_filter,show F {1,3}=3 by decide,show m {1,3}=2 by decide,mem_Ioc]
  simp [primeGen]
  constructor
  · rintro ⟨⟨l,t⟩,_,_,g⟩
    by_contra ne
    apply g 2 2 <;> omega
  rintro rfl
  norm_num
  intros
  omega

theorem refute_claim_2 : ¬ claim_2 := by
  intro r
  obtain ⟨v,s,w⟩ := collision
  have t := (r {1,2,3,5,7} (-4) {1,3} v s w
    (by simp) (by simp) (by decide) (by decide)).2
  simp [h,generatorsA,generatorsB,show m {1,2,3,5,7}=4 by decide,show m {1,3}=2 by decide] at t

-- The following proofs establish both shift laws away from a collision with zero.
-- For Lemma 7 strict positivity of m+d is proved for each of the two injections.
variable {A B C : Gaps} {x y : ℕ}

theorem mSpec (A : Gaps) : 1 ≤ m A ∧ m A ≤ F A+1 ∧ m A ∉ A := by
  obtain ⟨j,a⟩ := mem_sdiff.mp (min'_mem _ (candidates A))
  exact ⟨(mem_Icc.mp j).1,(mem_Icc.mp j).2,a⟩

theorem mLe (p : 0 < x) (u : x ∉ A) : m A ≤ x := by
  by_cases l : x ≤ F A+1
  · exact min'_le _ _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨p,l⟩,u⟩)
  have := (mSpec A).2.1
  omega

theorem topGap (e : A ≠ ∅) : F A ∈ A := by
  simpa [F] using sup_mem_of_nonempty (f:=id) (nonempty_iff_ne_empty.mpr e)

theorem notGap (l : F A < x) : x ∉ A := fun h => not_lt.mpr (boundedGaps h) l

theorem effIff : x ∈ eff A ↔ F A < x ∧ primeGen A x := by
  constructor
  · intro s
    exact ⟨(mem_Ioc.mp (mem_filter.mp s).1).1,(mem_filter.mp s).2⟩
  rintro ⟨l,g⟩
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,?_⟩,g⟩
  by_contra! gt
  obtain ⟨p,_,u⟩ := mSpec A
  exact g.2.2 (m A) (x-m A) p (by omega) u (notGap (by omega)) (by omega)

theorem effBound (A : Gaps) : h A ≤ m A := by
  simpa [h,eff,Nat.card_Ioc] using (card_le_card (filter_subset (primeGen A) (Ioc (F A) (F A+m A))))

theorem gapSize (v : valid A) : F A ≤ 2*A.card := by
  by_cases a : A=∅
  · simp [a,F]
  have sub : Icc 1 (F A) ⊆ A ∪ A.image (F A-·) := by
    intro i u
    obtain ⟨l,t⟩ := mem_Icc.mp u
    by_cases iA : i ∈ A
    · exact mem_union_left _ iA
    apply mem_union_right
    have d : F A-i ∈ A := by
      by_contra b
      exact v.2 _ _ iA b (by rw [Nat.add_sub_of_le t];exact topGap a)
    exact mem_image.mpr ⟨_,d,Nat.sub_sub_self t⟩
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simpa [Nat.card_Icc,two_mul] using b

theorem memLevel {g : ℕ} : A ∈ level g ↔ valid A ∧ A.card=g := by
  refine ⟨fun a => (mem_filter.mp a).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  intro x m
  have p : x ≠ 0 := fun e => h.1.1 (e ▸ m)
  exact mem_Icc.mpr ⟨by omega,(boundedGaps m).trans (by rw [←h.2];exact gapSize h.1)⟩

theorem strongIff : ∀ A, valid A → (strong A ↔ primeGen A (F A+m A)) := by
  intro A v
  obtain ⟨p,_,u⟩ := mSpec A
  have hi : F A < F A+m A := by omega
  constructor
  · intro s
    by_cases a : F A < m A
    · refine ⟨by omega,notGap hi,?_⟩
      intro x y i j gx gy
      have := mLe i gx
      have := mLe j gy
      omega
    rcases s with rfl|s
    · exact (a (by simp [F];exact p)).elim
    obtain ⟨x,g,ng⟩ := s
    obtain ⟨l,t⟩ := mem_Ioc.mp (mem_filter.mp g).1
    obtain ⟨px,gx,irr⟩ := (effIff.mp g).2
    by_cases e : x=F A+m A
    · exact e ▸ (effIff.mp g).2
    have lb (i : ℕ) (q : 0 < i) (j : i ∉ A.erase (F A)) : m A ≤ i := by
      by_cases eq : i=F A
      · omega
      exact mLe q (fun h => j (mem_erase.mpr ⟨eq,h⟩))
    exfalso
    apply ng
    refine ⟨px,fun h => gx (mem_of_mem_erase h),?_⟩
    intro i j pi pj a b eq
    have li := lb i pi a
    have lj := lb j pj b
    exact irr i j pi pj (fun h => a (mem_erase.mpr ⟨by omega,h⟩))
      (fun h => b (mem_erase.mpr ⟨by omega,h⟩)) eq
  intro t
  by_cases n : A=∅
  · exact Or.inl n
  have pos : 0 < F A := Nat.pos_of_ne_zero (fun e => v.1 (e ▸ topGap n))
  refine Or.inr ⟨_,effIff.mpr ⟨hi,t⟩,fun w => ?_⟩
  exact w.2.2 _ _ pos p (notMem_erase _ _) (fun h => u (mem_of_mem_erase h)) rfl

def leftSet (A : Gaps) (x : ℕ) := m A+x ≤ F A ∧ m A+x ∉ A
theorem byOffsets : ∀ A, valid A → F A < 2*m A →
    ∀ x, x ∈ Ioc (F A) (F A+m A) →
      (x ∈ eff A ↔ ¬∃ a b, leftSet A a ∧ leftSet A b ∧ x=2*m A+(a+b)) := by
  intro A _ _ x b
  obtain ⟨l,t⟩ := mem_Ioc.mp b
  constructor
  · rintro g ⟨i,j,⟨_,a⟩,⟨_,c⟩,e⟩
    have := (mSpec A).1
    exact (effIff.mp g).2.2.2 _ _ (by omega) (by omega) a c (by omega)
  intro s
  refine effIff.mpr ⟨l,by omega,notGap l,?_⟩
  intro i j p q a c e
  have := mLe p a
  have := mLe q c
  apply s
  refine ⟨i-m A,j-m A,⟨by omega,?_⟩,⟨by omega,?_⟩,by omega⟩
  · rwa [Nat.add_sub_of_le (mLe p a)]
  rwa [Nat.add_sub_of_le (mLe q c)]

theorem shiftExists : ∀ A (d : ℤ), valid A → (F A:ℤ) < 2*(m A:ℤ)+d →
    ∃ B, valid B ∧ shifted A d B := by
  intro A d _ low
  let ok (z : ℤ) := z=0 ∨ ∃ i : ℕ, 0 < i ∧ i ∉ A ∧ (i:ℤ)+d=z
  let B := (Icc 1 ((F A:ℤ)+d).toNat).filter fun x : ℕ => ¬ok x
  have large {z : ℤ} (l : (F A:ℤ)+d < z) : ok z := by
    have p : (F A:ℤ) < z-d := by omega
    exact Or.inr ⟨(z-d).toNat,by omega,notGap (by omega),by omega⟩
  have test (x : ℕ) : x ∉ B ↔ ok x := by
    by_cases b : ok x
    · exact ⟨fun _ => b,fun _ m => (mem_filter.mp m).2 b⟩
    have p : x ≠ 0 := fun e => b (Or.inl (by simp [e]))
    have l : (x:ℤ) ≤ F A+d := le_of_not_gt (fun h => b (large h))
    exact ⟨fun m => (m (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,b⟩)).elim,
      fun h => (b h).elim⟩
  refine ⟨B,⟨(test 0).mpr (Or.inl rfl),?_⟩,?_⟩
  · intro x y a b
    apply (test _).mpr
    rw [Nat.cast_add]
    rcases (test x).mp a with e|⟨i,p,u,t⟩
    · rw [e,zero_add];exact (test y).mp b
    rcases (test y).mp b with e|⟨j,q,v,s⟩
    · rw [e,add_zero];exact (test x).mp a
    have := mLe p u
    have := mLe q v
    exact large (by omega)
  intro z
  constructor
  · rintro ⟨i,m,rfl⟩
    exact (test i).mp m
  intro u
  have hz : 0 ≤ z := by
    rcases u with rfl|⟨i,p,g,rfl⟩
    · exact le_rfl
    have := mLe p g
    have := (mSpec A).2.1
    omega
  exact ⟨z.toNat,(test _).mpr (by rw [Int.toNat_of_nonneg hz];exact u),by omega⟩

def L (A : Gaps) := Icc 1 (F A) \ A
noncomputable def R (A : Gaps) := Ioc (F A) (F A+m A) \ eff A

theorem sizeL (v : valid A) : (L A).card + A.card = F A := by
  have sub : A ⊆ Icc 1 (F A) := by
    intro x u
    have l : x ≠ 0 := fun e => v.1 (e ▸ u)
    exact mem_Icc.mpr ⟨by omega,boundedGaps u⟩
  have := card_le_card sub
  rw [Nat.card_Icc] at this
  rw [L,card_sdiff_of_subset sub,Nat.card_Icc]
  omega

theorem sizeR (A : Gaps) : (R A).card+h A=m A := by
  have sub : eff A ⊆ Ioc (F A) (F A+m A) := filter_subset _ _
  have := effBound A
  rw [R,card_sdiff_of_subset sub,Nat.card_Ioc]
  unfold h at *
  omega

theorem threeM (v : valid A) (o : orderly A) : F A < 3*m A := by
  have z := (strongIff _ v).mp o.1
  let J := (L A).image (F A + m A - ·)
  have sub : Ico 1 (m A) ∪ J ⊆ A := by
    intro x u
    rcases mem_union.mp u with a|b
    · obtain ⟨p,l⟩ := mem_Ico.mp a
      exact by_contra fun n => (not_lt.mpr (mLe p n)) l
    obtain ⟨y,w,rfl⟩ := mem_image.mp b
    obtain ⟨i,t⟩ := mem_sdiff.mp w
    obtain ⟨l,p⟩ := mem_Icc.mp i
    have := (mSpec A).1
    exact by_contra fun g => z.2.2 y _ l (by omega) t g (by omega)
  have d : Disjoint (Ico 1 (m A)) J := by
    refine disjoint_left.mpr fun x i j => ?_
    obtain ⟨y,w,rfl⟩ := mem_image.mp j
    have := (mem_Ico.mp i).2
    have := (mem_Icc.mp (mem_sdiff.mp w).1).2
    omega
  have e : J.card=(L A).card := by
    apply card_image_of_injOn
    intro x a y b t
    have := (mem_Icc.mp (mem_sdiff.mp a).1).2
    have := (mem_Icc.mp (mem_sdiff.mp b).1).2
    dsimp at t
    omega
  have k := card_le_card sub
  rw [card_union_of_disjoint d,Nat.card_Ico,e] at k
  have := sizeL v
  have := effBound A
  have := o.2
  omega

theorem misses (u : x ∈ L A) (g : y ∉ A) (p : 0 < y)
    (lo : F A < x+y) (hi : x+y ≤ F A+m A) : x ∈ (R A).image (·-y) := by
  obtain ⟨i,t⟩ := mem_sdiff.mp u
  exact mem_image.mpr ⟨x+y,mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,fun e =>
    (effIff.mp e).2.2.2 _ _ (mem_Icc.mp i).1 p t g rfl⟩,by omega⟩

theorem orderlyBound : ∀ A, valid A → orderly A → F A < 2*m A := by
  intro A v o
  obtain ⟨p,_,u⟩ := mSpec A
  have t := threeM v o
  have sub : L A ⊆ (R A).image (·-m A) ∪ (R A).image (·-(m A+m A)) := by
    intro x s
    obtain ⟨i,k⟩ := mem_sdiff.mp s
    obtain ⟨l,b⟩ := mem_Icc.mp i
    have := mLe l k
    by_cases h : F A < x+m A
    · exact mem_union_left _ (misses s u p h (by omega))
    exact mem_union_right _ (misses s (v.2 _ _ u u) (by omega) (by omega) (by omega))
  have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have := sizeL v
  have := sizeR A
  have := o.2
  omega

theorem orderlyIneq : ∀ A, valid A → orderly A → F A+h A ≤ m A+A.card := by
  intro A v o
  obtain ⟨p,_,u⟩ := mSpec A
  have t := orderlyBound A v o
  have sub : L A ⊆ (R A).image (·-m A) := by
    intro x s
    obtain ⟨i,k⟩ := mem_sdiff.mp s
    obtain ⟨l,b⟩ := mem_Icc.mp i
    have := mLe l k
    exact misses s u p (by omega) (by omega)
  have := (card_le_card sub).trans card_image_le
  have := sizeR A
  have := sizeL v
  omega

-- Requiring the least positive element to stay positive suffices.
variable {d : ℤ}
theorem shiftAway (s : shifted A d B) (l : 0 < (m A:ℤ)+d) :
    (∀ i : ℕ, 0 < i → i ∉ A → 0 < (i:ℤ)+d ∧ ((i:ℤ)+d).toNat ∉ B) ∧
    ∀ j : ℕ, 0 < j → j ∉ B → ∃ i : ℕ, 0 < i ∧ i ∉ A ∧ (i:ℤ)+d=j := by
  constructor
  · intro i p u
    have := mLe p u
    obtain ⟨j,m,e⟩ := (s _).mpr (Or.inr ⟨i,p,u,rfl⟩)
    exact ⟨by omega,by rw [←e,Int.toNat_natCast];exact m⟩
  intro j p u
  exact ((s j).mp ⟨j,u,rfl⟩).resolve_left (by omega)

theorem shiftedBasic (s : shifted A d B) (l : 0 < (m A:ℤ)+d)
    (va : valid A) (v : valid B) :
    (F B:ℤ)=F A+d ∧ (m B:ℤ)=m A+d ∧ (B.card:ℤ)=A.card+d := by
  obtain ⟨toB,toA⟩ := shiftAway s l
  obtain ⟨p,r,u⟩ := mSpec A
  obtain ⟨p',_,w⟩ := mSpec B
  have eq : (m B:ℤ)=m A+d := by
    have := mLe (by omega : 0 < ((m A:ℤ)+d).toNat) (toB _ p u).2
    obtain ⟨i,q,a,e⟩ := toA _ p' w
    have := mLe q a
    omega
  have top : (F B:ℤ)=F A+d := by
    apply le_antisymm
    · by_contra! high
      have ne : B ≠ ∅ := fun e => by have h := congrArg F e;rw [show F ∅=0 by rfl] at h;omega
      have h := (toB ((F B:ℤ)-d).toNat (by omega) (notGap (by omega))).2
      exact h (by rw [show (((F B:ℤ)-d).toNat+d).toNat=F B by omega];exact topGap ne)
    by_contra! high
    have b := notGap (A:=B) (x:=((F A:ℤ)+d).toNat) (by omega)
    obtain ⟨i,t,a,k⟩ := toA _ (by omega) b
    have ne : A ≠ ∅ := fun e => by have h0 := congrArg F e;rw [show F ∅=0 by rfl] at h0;omega
    exact a (by rw [show i=F A by omega];exact topGap ne)
  refine ⟨top,eq,?_⟩
  have size : (L A).card=(L B).card := by
    refine card_bij (fun i _ => ((i:ℤ)+d).toNat) ?_ ?_ ?_
    · intro i x
      obtain ⟨t,u⟩ := mem_sdiff.mp x
      obtain ⟨p,a⟩ := mem_Icc.mp t
      obtain ⟨j,n⟩ := toB _ p u
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,n⟩
    · intro i x j y e
      have := (toB _ (mem_Icc.mp (mem_sdiff.mp x).1).1 (mem_sdiff.mp x).2).1
      have := (toB _ (mem_Icc.mp (mem_sdiff.mp y).1).1 (mem_sdiff.mp y).2).1
      omega
    intro j y
    obtain ⟨t,u⟩ := mem_sdiff.mp y
    obtain ⟨p,a⟩ := mem_Icc.mp t
    obtain ⟨i,k,g,e⟩ := toA _ p u
    exact ⟨i,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨k,by omega⟩,g⟩,by omega⟩
  have := sizeL v
  have := sizeL va
  omega

def sums (A : Gaps) (t : ℕ) := ∃ i j, leftSet A i ∧ leftSet A j ∧ t=i+j

theorem missingIff (v : valid A) (f : F A < 2*m A) :
    x ∈ R A ↔ ∃ t, sums A t ∧ x=2*m A+t ∧ m A+t ≤ F A := by
  constructor
  · intro w
    obtain ⟨i,n⟩ := mem_sdiff.mp w
    rw [byOffsets A v f x i,not_not] at n
    obtain ⟨a,b,g,h,e⟩ := n
    have := (mem_Ioc.mp i).2
    exact ⟨a+b,⟨a,b,g,h,rfl⟩,e,by omega⟩
  rintro ⟨_,⟨a,b,i,j,rfl⟩,e,l⟩
  have t : x ∈ Ioc (F A) (F A+m A) := mem_Ioc.mpr ⟨by omega,by omega⟩
  exact mem_sdiff.mpr ⟨t,fun g => (byOffsets A v f x t).mp g ⟨a,b,i,j,e⟩⟩

theorem strongSum (v : valid A) (f : F A < 2*m A) :
    strong A ↔ ¬∃ t, sums A t ∧ m A+t=F A := by
  have p : F A < F A+m A := by have := (mSpec A).1;omega
  have b : F A+m A ∈ Ioc (F A) (F A+m A) := mem_Ioc.mpr ⟨p,le_rfl⟩
  have t : F A+m A ∈ eff A ↔ primeGen A (F A+m A) := effIff.trans (and_iff_right p)
  rw [strongIff _ v,←t,byOffsets A v f _ b]
  apply not_congr
  constructor
  · rintro ⟨a,c,g,h,e⟩
    exact ⟨_,⟨a,c,g,h,rfl⟩,by omega⟩
  rintro ⟨_,⟨a,c,g,h,rfl⟩,e⟩
  exact ⟨a,c,g,h,by omega⟩

theorem shiftedCounts (s : shifted A d B) (l : 0 < (m A:ℤ)+d)
    (v : valid A) (w : valid B) (f : F A < 2*m A) (g : F B < 2*m B) :
    (strong A ↔ strong B) ∧ m A+h B=m B+h A := by
  obtain ⟨top,mm,_⟩ := shiftedBasic s l v w
  obtain ⟨toB,toA⟩ := shiftAway s l
  have a := (mSpec A).1
  have b := (mSpec B).1
  have left : leftSet A=leftSet B := by
    funext i
    apply propext
    constructor
    · rintro ⟨t,u⟩
      have eq : (((m A+i:ℕ):ℤ)+d).toNat=m B+i := by omega
      exact ⟨by omega,eq ▸ (toB (m A+i) (by omega) u).2⟩
    rintro ⟨t,u⟩
    obtain ⟨j,_,m',e⟩ := toA (m B+i) (by omega) u
    exact ⟨by omega,by rwa [show m A+i=j by omega]⟩
  have sumsEq : sums A=sums B := by unfold sums;rw [left]
  constructor
  · rw [strongSum v f,strongSum w g,sumsEq]
    exact not_congr (exists_congr fun _ => and_congr_right fun _ => by omega)
  have size : (R A).card=(R B).card := by
    refine card_bij (fun x _ => ((x:ℤ)+2*d).toNat) ?_ ?_ ?_
    · intro x i
      obtain ⟨t,h,e,z⟩ := (missingIff v f).mp i
      exact (missingIff w g).mpr ⟨t,sumsEq ▸ h,by omega,by omega⟩
    · intro x i y j eq
      obtain ⟨_,_,e,_⟩ := (missingIff v f).mp i
      obtain ⟨_,_,e',_⟩ := (missingIff v f).mp j
      omega
    intro y j
    obtain ⟨t,h,e,z⟩ := (missingIff w g).mp j
    exact ⟨2*m A+t,(missingIff v f).mpr ⟨t,sumsEq.symm ▸ h,rfl,by omega⟩,by omega⟩
  have := sizeR A
  have := sizeR B
  omega

theorem positiveIndices {g e : ℕ} (a : g < 2*e)
    (i : 0 ≤ 2*(g:ℤ)-2*e+1) (_j : 0 ≤ (g:ℤ)-e+1) :
    0 < g ∧ 0 < (2*(g:ℤ)-2*e+1).toNat ∧ e ≤ g := by
  omega

theorem groupsLe {g e g' e' : ℕ} (a : g < 2*e) (b : g' < 2*e')
    (c : (g:ℤ)-e=(g':ℤ)-e') (q' : 0 < g') (p : 0 < e') :
    (bucket g e).card ≤ (bucket g' e').card := by
  let d := (e':ℤ)-e
  have move (A) (u : A ∈ bucket g e) :
      ∃ B ∈ bucket g' e', shifted A d B ∧ 0 < (m A:ℤ)+d := by
    obtain ⟨t,_,s,l⟩ := mem_filter.mp u
    obtain ⟨v,k⟩ := memLevel.mp t
    have o : orderly A := ⟨s,by omega⟩
    have hb := effBound A
    have fb := orderlyIneq A v o
    have la : 0 < (m A:ℤ)+d := by unfold d; omega
    have lt : (F A:ℤ) < 2*m A+d := by unfold d; omega
    obtain ⟨B,w,z⟩ := shiftExists A d v lt
    obtain ⟨q,eq,y⟩ := shiftedBasic z la v w
    have card : B.card=g' := by unfold d at *; omega
    have ne : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨s',y'⟩ := shiftedCounts z la v w (orderlyBound A v o) (by omega)
    refine ⟨B,mem_filter.mpr ⟨memLevel.mpr ⟨w,card⟩,ne,s'.mp s,?_⟩,z,la⟩
    unfold d at *
    omega
  choose! f hf using move
  refine card_le_card_of_injOn f (s:=bucket g e) (t:=bucket g' e') (fun _ m => (hf _ m).1) ?_
  have test (A) (u : A ∈ bucket g e) (x : ℕ) (pos : 0 < x) :
      x ∉ A ↔ 0 < (x:ℤ)+d ∧ ((x:ℤ)+d).toNat ∉ f A := by
    obtain ⟨_,s,l⟩ := hf A u
    obtain ⟨a,b⟩ := shiftAway s l
    refine ⟨a x pos,?_⟩
    rintro ⟨k,m⟩
    obtain ⟨i,_,v,e⟩ := b _ (by omega) m
    rwa [show x=i by omega]
  intro A u B v eq
  ext x
  by_cases z : x=0
  · subst x
    simp [(memLevel.mp (mem_filter.mp u).1).1.1,(memLevel.mp (mem_filter.mp v).1).1.1]
  apply not_iff_not.mp
  rw [test A u x (by omega),test B v x (by omega),eq]


theorem prove_claim_3 : claim_3 := by
  intro g e a i j
  obtain ⟨hg,hg',_⟩ := positiveIndices a i j
  apply le_antisymm <;> apply groupsLe <;> omega

end Audit.A10323
