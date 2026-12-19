import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8337

open Finset Filter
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
def strong (A : Gaps) := A=∅ ∨ ¬eff A ⊆ eff (A.erase (F A))
def step (A B : Gaps) := valid A ∧ valid B ∧ (∃ x ∈ eff A, B=insert x A) ∧ eff B ⊆ eff A
def weak := Relation.ReflTransGen step
def orderly (A : Gaps) := strong A ∧ A.card < 2*h A

-- 2g is a proved search bound for all gap sets of genus g.
noncomputable def level (g : ℕ) :=
  (Icc 1 (2*g)).powerset.filter fun A => valid A ∧ A.card=g
noncomputable def desc (A : Gaps) (g : ℕ) := (level g).filter (weak A)
noncomputable abbrev phi : ℝ := Real.goldenRatio

def claim_1 : Prop := ∀ A, valid A → (strong A ↔ primeGen A (F A+m A))
def claim_2 : Prop := ∀ A, valid A → ∀ g : ℕ,
    (desc A g).card ≤ (h A).choose (g-A.card) ∧
    ((desc A g).card:ℝ) ≤ phi^((g:ℤ)-A.card+h A)
def claim_3 : Prop := ∃ S : ℝ,
    Tendsto (fun g : ℕ => ((level g).card:ℝ)/phi^g) atTop (nhds S)

noncomputable def fixedMF (u f : ℕ) := (Icc 1 f).powerset.filter fun A =>
  valid A ∧ strong A ∧ m A=u ∧ F A=f
def claim_4 : Prop := ∀ u f : ℕ, 0 < u → 0 < f →
    (∑ A ∈ fixedMF u f, phi^((h A:ℤ)-A.card)) ≤
      5*((f:ℝ)-u)*(1.618/phi)^((f:ℤ)-u-1)
def claim_5 : Prop := ∀ A, valid A → orderly A → F A < 2*m A
def claim_6 : Prop := ∀ A, valid A → orderly A → F A+h A ≤ m A+A.card
def claim_7 : Prop := ∀ A B, valid A → orderly A → weak A B → F B < 3*m B
noncomputable def secondGroup (g : ℕ) :=
  ((Icc 1 (2*g)).powerset).filter fun A =>
    valid A ∧ A.card ≤ g ∧ strong A ∧ g ≤ A.card + h A ∧ 3*A.card < g+3*h A
def claim_8 : Prop := ∀ g, (∑ A ∈ secondGroup g, (desc A g).card) ≤
    ((level g).filter (fun B => F B < 3*m B)).card

-- Equality of sets in ℤ, so negative translations are not truncated.
def shifted (A : Gaps) (d : ℤ) (B : Gaps) :=
  ∀ z : ℤ, (∃ i : ℕ, i ∉ B ∧ (i:ℤ)=z) ↔
    z=0 ∨ ∃ i : ℕ, 0 < i ∧ i ∉ A ∧ (i:ℤ)+d=z
def claim_9 : Prop := ∀ A d B, valid A → shifted A d B → valid B →
    (F B:ℤ)=F A+d ∧ (m B:ℤ)=m A+d ∧ (B.card:ℤ)=A.card+d
def claim_10 : Prop := ∀ A (d : ℤ), valid A → (F A:ℤ) < 2*(m A:ℤ)+d →
    ∃ B, valid B ∧ shifted A d B
def leftSet (A : Gaps) (x : ℕ) := m A+x ≤ F A ∧ m A+x ∉ A
def claim_11 : Prop := ∀ A, valid A → F A < 2*m A →
    ∀ x, x ∈ Ioc (F A) (F A+m A) →
      (x ∈ eff A ↔ ¬∃ a b, leftSet A a ∧ leftSet A b ∧ x=2*m A+(a+b))
def claim_12 : Prop := ∀ A d B, valid A → shifted A d B → valid B →
    F A < 2*m A → F B < 2*m B →
      (strong A ↔ strong B) ∧ m A+h B=m B+h A

noncomputable def groupSize (g e : ℤ) :=
  ((level g.toNat).filter (fun A => (A.card:ℤ)=g ∧ strong A ∧ (h A:ℤ)=e)).card
def claim_13 : Prop := ∀ g e : ℕ, g < 2*e →
    groupSize g e = groupSize (2*(g:ℤ)-2*e+1) ((g:ℤ)-e+1)
def claim_14 : Prop := Summable fun i : ℕ =>
    (groupSize (2*(i:ℤ)+1) ((i:ℤ)+1):ℝ)*phi^(-(i:ℤ))

structure Data where
  M : ℕ
  f : ℕ
  d : ℕ
  pm : 0 < M
  pd : 0 < d
  df : d < f
def good (q : Data) (S U : Gaps) :=
  U ⊆ S ∧ (∀ x ∈ U, ∀ y ∈ U, x+y ≠ q.f+q.M) ∧
  ∀ x ∈ U, x+q.M ∈ S → x+q.M ∈ U
noncomputable def adm (q : Data) (S : Gaps) := S.powerset.filter (good q S)
def E (q : Data) (S U : Gaps) :=
  S.filter fun x => x ∉ U ∧ x+q.M ∉ U ∧ x-q.d ∈ U
def D (q : Data) (U : Gaps) := U.filter fun x => x+q.M ∈ U
noncomputable def term (q : Data) (S U : Gaps) :=
  phi^(((D q U).card:ℤ)-(E q S U).card)
noncomputable def weight (q : Data) (S : Gaps) := ∑ U ∈ adm q S, term q S U
def line (q : Data) (r : ℕ) := (Icc q.M q.f).filter fun x => x % q.M=r
def dual (q : Data) (r : ℕ) := (q.f+q.M-r)%q.M
def len (q : Data) (r : ℕ) := (line q r).card
def slab (q : Data) (r : ℕ) := line q r ∪ line q (dual q r)
def steps (q : Data) (r : ℕ) := (dual q r-r + 2*q.d-1)/(2*q.d)
def strip (q : Data) (r : ℕ) :=
  (range (steps q r)).biUnion fun i => slab q (r+i*q.d)
abbrev Sig := ℕ × ℕ
def signature (q : Data) (r : ℕ) (U : Gaps) : Sig :=
  (len q r-(U ∩ line q r).card,(U ∩ line q (dual q r)).card)
def joined (l : ℕ) (u : Sig) := (l-u.1-1)+(u.2-1)
def betweenCount (l : ℕ) (u v : Sig) :=
  (if v.1=l then l-u.1 else v.1-u.1-1) + (if u.2=0 then v.2 else v.2-u.2-1)
def bands (l : ℕ) := ((range (l+1)) ×ˢ (range (l+1))).filter fun z => z.2 ≤ z.1
abbrev IndexS (l : ℕ) := ↥(bands l)
noncomputable def W (l : ℕ) : Matrix (IndexS l) (IndexS l) ℝ :=
  Matrix.of fun u v => phi^((joined l u:ℤ)-betweenCount l u v)
noncomputable def terminal (l : ℕ) (u : IndexS l) := phi^(joined l u)

def claim_15 : Prop := ∀ q, let S := Ioo (q.M+q.d) q.f
    weight q S ≤ 1.618^(S.card+q.d+2)
def claim_16 : Prop := ∀ q (S : Gaps), 0 ∉ S → ∀ k : ℤ,
    weight q (S.filter fun x : ℕ => k < (x:ℤ)) ≤ weight q S
def claim_17 : Prop := ∀ q A B, 0 ∉ A → 0 ∉ B →
    (∀ x ∈ A, ∀ y ∈ B, x+y ≠ q.f+q.M) →
    (∀ x ∈ A, ∀ y ∈ B, x % q.M ≠ y % q.M) →
      weight q (A ∪ B) ≤ weight q A * weight q B
def claim_18 : Prop := ∀ q r, r < q.M → r ≠ dual q r → ∀ U,
    good q (slab q r) U → (D q U).card=joined (len q r) (signature q r U)
def claim_19 : Prop := ∀ q r, r < q.M → r ≠ dual q r →
    let S := slab q r
    let b := (1.618:ℝ)^S.card
    let A := S.erase (r+q.M)
    (len q r=1 → S.card=2 ∧ weight q S ≤ 3 ∧ weight q A ≤ 2 ∧ 2 < 0.7726*b ∧
      weight q (A.erase (q.f-r))=1 ∧ 1 < 0.3820*b) ∧
    (len q r=2 → S.card=4 ∧ weight q S ≤ 4+2*phi ∧ 4+2*phi < 1.0559*b ∧
      weight q A ≤ 4+phi ∧ 4+phi < 0.8198*b ∧
      weight q (A.erase (q.f-q.M-r)) ≤ 4 ∧ 4 < 0.5837*b)
def claim_20 : Prop := ∀ q r, r < q.M → r ≠ dual q r → 3 ≤ len q r →
    (slab q r).card=2*len q r ∧ weight q (slab q r) ≤ 0.8755*1.618^(slab q r).card
def claim_21 : Prop := ∀ q r, r < q.M → r ≠ dual q r → 3 ≤ len q r →
    weight q (strip q r) ≤ 1.618^(strip q r).card
def claim_22 : Prop := ∀ q r, r < q.M → r=dual q r →
    (slab q r).card=len q r ∧ weight q (slab q r) ≤ 1.618^(slab q r).card
def claim_23 : Prop := ∀ q r, r < q.M → ∀ U, good q (strip q r) U →
    ∀ i, i+1 < steps q r →
      let a := r+i*q.d
      let b := r+(i+1)*q.d
      ((E q (strip q r) U).filter (fun x => x % q.M=b ∨ x % q.M=dual q a)).card =
        betweenCount (len q r) (signature q a U) (signature q b U)
def claim_24 : Prop := ∀ q r, r < q.M → 0 < steps q r →
    let l := len q r
    weight q (strip q r) ≤ ∑ u, ((W l ^ (steps q r-1)).mulVec (terminal l)) u
def claim_25 : Prop := ∀ q r, r < q.M → len q r=1 →
    weight q (strip q r) < 1.1460*1.618^(strip q r).card
def claim_26 : Prop := ∀ q r, r < q.M → len q r=2 →
    weight q (strip q r) < 1.0559*1.618^(strip q r).card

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

theorem prove_claim_1 : claim_1 := by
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
    obtain ⟨x,g,ng⟩ := not_subset.mp s
    obtain ⟨l,t⟩ := mem_Ioc.mp (mem_filter.mp g).1
    obtain ⟨px,gx,irr⟩ := (effIff.mp g).2
    by_cases e : x=F A+m A
    · exact e ▸ (effIff.mp g).2
    have lb (i : ℕ) (q : 0 < i) (j : i ∉ A.erase (F A)) : m A ≤ i := by
      by_cases eq : i=F A
      · omega
      exact mLe q (fun h => j (mem_erase.mpr ⟨eq,h⟩))
    have fl : F (A.erase (F A)) ≤ F A :=
      Finset.sup_le (f:=id) fun _ h => boundedGaps (mem_of_mem_erase h)
    exfalso
    apply ng
    refine effIff.mpr ⟨fl.trans_lt l,px,fun h => gx (mem_of_mem_erase h),?_⟩
    intro i j pi pj a b eq
    have li := lb i pi a
    have lj := lb j pj b
    exact irr i j pi pj (fun h => a (mem_erase.mpr ⟨by omega,h⟩))
      (fun h => b (mem_erase.mpr ⟨by omega,h⟩)) eq
  intro t
  by_cases n : A=∅
  · exact Or.inl n
  have pos : 0 < F A := Nat.pos_of_ne_zero (fun e => v.1 (e ▸ topGap n))
  refine Or.inr fun z => ?_
  have w := (effIff.mp (z (effIff.mpr ⟨hi,t⟩))).2
  exact w.2.2 _ _ pos p (notMem_erase _ _) (fun h => u (mem_of_mem_erase h)) rfl

theorem prove_claim_11 : claim_11 := by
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

-- The ordinary semigroup {0,2,3,...} is strongly descended.
theorem ordinary : valid {1} ∧ eff {1}={2,3} ∧ strong {1} := by
  have v : valid {1} := by simp [valid];omega
  have a : F {1}=1 := by decide
  have b : m {1}=2 := by decide
  have e : eff {1}={2,3} := by
    ext i
    rw [eff,mem_filter,a,b,mem_Ioc]
    simp [primeGen]
    constructor
    · omega
    intro hi
    refine ⟨by omega,by omega,by omega,?_⟩
    intros
    omega
  exact ⟨v,e,(prove_claim_1 _ v).mpr ((effIff.mp (show F {1}+m {1} ∈ eff {1} by rw [a,b,e];decide)).2)⟩

theorem refute_claim_4 : ¬claim_4 := by
  intro r
  have hp := Real.goldenRatio_pos
  have s := r 2 1 (by decide) (by decide)
  have b : 0 ≤ ∑ A ∈ fixedMF 2 1, phi^((h A:ℤ)-A.card) :=
    sum_nonneg fun _ _ => (zpow_pos hp _).le
  have j := b.trans s
  norm_num at j
  have p : 0 < 1.618/phi := div_pos (by norm_num) hp
  exact (not_lt.mpr j) (by norm_num; positivity)

theorem refute_claim_13 : ¬claim_13 := by
  intro r
  obtain ⟨v,e,s⟩ := ordinary
  have pos : 0 < groupSize 1 2 := by
    apply card_pos.mpr
    exact ⟨{1},mem_filter.mpr ⟨memLevel.mpr ⟨v,by simp⟩,by simp [s,h,e]⟩⟩
  have z : groupSize (-1) 0=0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun A p => by have := (mem_filter.mp p).2.1;omega
  have t := r 1 2 (by decide)
  norm_num at t
  omega

theorem shiftEx : valid {1,3} ∧ shifted {1,3} (-2) {1} ∧ eff {1,3}={5} := by
  refine ⟨by simp [valid];omega,?_,?_⟩
  · intro z
    simp only [mem_singleton,mem_insert]
    constructor
    · rintro ⟨i,ne,rfl⟩
      by_cases l : i=0
      · simp [l]
      exact Or.inr ⟨i+2,by omega,by omega,by omega⟩
    rintro (rfl|⟨i,p,u,rfl⟩)
    · exact ⟨0,by omega,by simp⟩
    exact ⟨i-2,by omega,by omega⟩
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

theorem refute_claim_9 : ¬claim_9 := by
  intro r
  have t := (r _ _ _ shiftEx.1 shiftEx.2.1 ordinary.1).2.1
  rw [show m {1,3}=2 by decide,show m {1}=2 by decide] at t
  omega

theorem refute_claim_12 : ¬claim_12 := by
  intro r
  have t := (r _ _ _ shiftEx.1 shiftEx.2.1 ordinary.1 (by decide) (by decide)).2
  simp [h,shiftEx.2.2,ordinary.2.1,show m {1,3}=2 by decide,show m {1}=2 by decide] at t

theorem prove_claim_10 : claim_10 := by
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

theorem pathInfo (w : weak A B) : A ⊆ B ∧ eff B ⊆ eff A ∧ B \ A ⊆ eff A := by
  induction w with
  | refl => simp
  | @tail D E _ s ih =>
    obtain ⟨_,_,⟨x,a,rfl⟩,e⟩ := s
    refine ⟨ih.1.trans (subset_insert _ _),e.trans ih.2.1,?_⟩
    intro y u
    obtain ⟨l,j⟩ := mem_sdiff.mp u
    rcases mem_insert.mp l with rfl|b
    · exact ih.2.1 a
    exact ih.2.2 (mem_sdiff.mpr ⟨b,j⟩)

theorem pp : 0 < phi := Real.goldenRatio_pos

theorem binPower (a b : ℕ) : (a.choose b:ℝ) ≤ phi^(b+a) := by
  have p := pp
  by_cases l : a < b
  · rw [Nat.choose_eq_zero_of_lt l,Nat.cast_zero]
    positivity
  have eq : phi⁻¹+1=phi := by
    apply mul_left_cancel₀ p.ne'
    rw [mul_add,mul_inv_cancel₀ p.ne']
    linarith [show phi^2=phi+1 from Real.goldenRatio_sq]
  have hh : phi⁻¹^b * (1:ℝ)^(a-b)*(a.choose b:ℝ) ≤ (phi⁻¹+1)^a := by
    rw [add_pow]
    exact single_le_sum (f:=fun i => phi⁻¹^i * (1:ℝ)^(a-i)*(a.choose i:ℝ))
      (fun i _ => by positivity) (mem_range.mpr (by omega))
  rw [eq,one_pow,mul_one,inv_pow,inv_mul_le_iff₀ (by positivity),←pow_add] at hh
  exact hh

theorem prove_claim_2 : claim_2 := by
  intro A _ g
  have count : (desc A g).card ≤ (h A).choose (g-A.card) := by
    unfold h
    rw [←card_powersetCard]
    refine card_le_card_of_injOn (fun B => B \ A) ?_ ?_
    · intro B b
      obtain ⟨l,w⟩ := mem_filter.mp b
      have t := pathInfo w
      exact mem_powersetCard.mpr ⟨t.2.2,by rw [card_sdiff_of_subset t.1,(memLevel.mp l).2]⟩
    intro B b C c e
    have y := congrArg (fun d : Gaps => d ∪ A) e
    simpa only [sdiff_union_of_subset (pathInfo (mem_filter.mp b).2).1,
      sdiff_union_of_subset (pathInfo (mem_filter.mp c).2).1] using y
  refine ⟨count,?_⟩
  rcases (desc A g).eq_empty_or_nonempty with eq|⟨B,b⟩
  · simpa [eq] using (zpow_pos pp ((g:ℤ)-A.card+h A)).le
  obtain ⟨v,w⟩ := mem_filter.mp b
  have l := (card_le_card (pathInfo w).1).trans_eq (memLevel.mp v).2
  rw [←Nat.cast_sub l,←Nat.cast_add,zpow_natCast]
  exact (Nat.cast_le.mpr count).trans (binPower _ _)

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
  have z := (prove_claim_1 _ v).mp o.1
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

theorem prove_claim_5 : claim_5 := by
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

theorem prove_claim_6 : claim_6 := by
  intro A v o
  obtain ⟨p,_,u⟩ := mSpec A
  have t := prove_claim_5 A v o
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

theorem prove_claim_7 : claim_7 := by
  intro A B v o w
  have t := pathInfo w
  have f : F B ≤ F A+m A := by
    apply Finset.sup_le
    intro x b
    by_cases u : x ∈ A
    · exact (boundedGaps u).trans (Nat.le_add_right _ _)
    exact (mem_Ioc.mp (mem_filter.mp (t.2.2 (mem_sdiff.mpr ⟨b,u⟩))).1).2
  obtain ⟨p,_,n⟩ := mSpec B
  have := mLe p (fun h => n (t.1 h))
  have := prove_claim_5 _ v o
  omega

theorem parent (s : step A B) : B.erase (F B)=A ∧ ¬strong B := by
  obtain ⟨_,_,⟨x,t,rfl⟩,e⟩ := s
  have p := (effIff.mp t).1
  have y : F (insert x A)=x := by
    apply le_antisymm _ (boundedGaps (mem_insert_self _ _))
    apply Finset.sup_le
    intro i m
    rcases mem_insert.mp m with rfl|m
    · exact le_rfl
    exact (boundedGaps m).trans p.le
  have b : (insert x A).erase (F (insert x A))=A := by
    rw [y,erase_insert (notGap p)]
  exact ⟨b,fun a => a.elim (insert_ne_empty _ _) (fun h => h (b.symm ▸ e))⟩

theorem nearest (a : strong A) (b : strong B) (u : weak A C) (v : weak B C) : A=B := by
  induction u with
  | refl =>
    rcases v.cases_tail with e|⟨_,_,s⟩
    · exact e
    exact ((parent s).2 a).elim
  | tail _ s ih =>
    rcases v.cases_tail with rfl|⟨D,w,t⟩
    · exact ((parent s).2 b).elim
    exact ih (((parent t).1.symm.trans (parent s).1) ▸ w)

theorem prove_claim_8 : claim_8 := by
  intro g
  have ok (A) (a : A ∈ secondGroup g) : valid A ∧ orderly A := by
    obtain ⟨v,_,s,k,l⟩ := (mem_filter.mp a).2
    exact ⟨v,s,by omega⟩
  have d : (secondGroup g : Set Gaps).PairwiseDisjoint (fun A => desc A g) := by
    intro A a B b ne
    exact disjoint_left.mpr fun _ u v => ne (nearest (ok A a).2.1 (ok B b).2.1
      (mem_filter.mp u).2 (mem_filter.mp v).2)
  rw [←card_biUnion d]
  apply card_le_card
  intro B u
  obtain ⟨A,a,m⟩ := mem_biUnion.mp u
  obtain ⟨l,w⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨l,prove_claim_7 A B (ok A a).1 (ok A a).2 w⟩

variable {q : Data} {S U : Gaps}
theorem admIff : U ∈ adm q S ↔ good q S U :=
  ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨mem_powerset.mpr a.1,a⟩⟩

theorem tpos (q : Data) (S U : Gaps) : 0 < term q S U := zpow_pos pp _

theorem prove_claim_16 : claim_16 := by
  intro q S _ k
  let T := S.filter fun x : ℕ => k < (x:ℤ)
  have sub : adm q T ⊆ adm q S := by
    intro U u
    obtain ⟨p,a,c⟩ := admIff.mp u
    refine admIff.mpr ⟨p.trans (filter_subset _ _),a,fun x m h => c x m ?_⟩
    have := (mem_filter.mp (p m)).2
    exact mem_filter.mpr ⟨h,by omega⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=term q S) sub (fun U _ _ => (tpos _ _ _).le))
  refine sum_le_sum fun U u => le_of_eq ?_
  have eq : E q T U=E q S U := by
    apply Subset.antisymm (filter_subset_filter _ (filter_subset _ _))
    intro x m
    obtain ⟨l,s⟩ := mem_filter.mp m
    have := (mem_filter.mp ((admIff.mp u).1 s.2.2)).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨l,by omega⟩,s⟩
  change term q T U=_
  rw [term,eq,term]

def apart (q : Data) (A B : Gaps) := ∀ x ∈ A, ∀ y ∈ B, x % q.M ≠ y % q.M

theorem restrictGood (u : good q S U) (a : A ⊆ S) : good q A (U ∩ A) :=
  ⟨inter_subset_right,fun x i y j => u.2.1 x (mem_inter.mp i).1 y (mem_inter.mp j).1,
    fun _ i j => mem_inter.mpr ⟨u.2.2 _ (mem_inter.mp i).1 (a j),j⟩⟩

theorem splitBits (u : good q (A ∪ B) U) (a : apart q A B) :
    (D q U ∩ A) ⊆ D q (U ∩ A) ∧ E q A (U ∩ A) ⊆ E q (A ∪ B) U := by
  have next (x) (i : x ∈ A) (j : x+q.M ∈ U) : x+q.M ∈ A :=
    (mem_union.mp (u.1 j)).resolve_right (fun h => a _ i _ h (Nat.add_mod_right _ _).symm)
  constructor
  · intro x s
    obtain ⟨t,m⟩ := mem_inter.mp s
    obtain ⟨b,c⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨b,m⟩,mem_inter.mpr ⟨c,next _ m c⟩⟩
  intro x s
  obtain ⟨l,b,c,e⟩ := mem_filter.mp s
  exact mem_filter.mpr ⟨mem_union_left _ l,fun h => b (mem_inter.mpr ⟨h,l⟩),
    fun h => c (mem_inter.mpr ⟨h,next _ l h⟩),(mem_inter.mp e).1⟩

theorem termSplit (u : good q (A ∪ B) U) (a : apart q A B) :
    term q (A ∪ B) U ≤ term q A (U ∩ A)*term q B (U ∩ B) := by
  obtain ⟨d,e⟩ := splitBits u a
  obtain ⟨d',e'⟩ := splitBits (show good q (B ∪ A) U by rwa [union_comm])
    (fun _ x _ y => (a _ y _ x).symm)
  rw [union_comm B A] at e'
  have g : D q U ⊆ D q (U ∩ A) ∪ D q (U ∩ B) := by
    intro x t
    rcases mem_union.mp (u.1 (mem_filter.mp t).1) with i|j
    · exact mem_union_left _ (d (mem_inter.mpr ⟨t,i⟩))
    exact mem_union_right _ (d' (mem_inter.mpr ⟨t,j⟩))
  have l := (card_le_card g).trans (card_union_le _ _)
  have k := card_le_card (union_subset e e')
  have dis : Disjoint (E q A (U ∩ A)) (E q B (U ∩ B)) :=
    disjoint_left.mpr fun _ x y => a _ (mem_filter.mp x).1 _ (mem_filter.mp y).1 rfl
  rw [card_union_of_disjoint dis] at k
  unfold term
  rw [←zpow_add₀ pp.ne']
  exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)

theorem prove_claim_17 : claim_17 := by
  intro q A B _ _ _ a
  let f := fun U : Gaps => (U ∩ A,U ∩ B)
  have inv (U) (u : U ∈ adm q (A ∪ B)) : (f U).1 ∪ (f U).2=U := by
    unfold f
    rw [←inter_union_distrib_left,inter_eq_left.mpr (admIff.mp u).1]
  unfold weight
  rw [sum_mul_sum,←sum_product (adm q A) (adm q B) (fun p => term q A p.1 * term q B p.2)]
  refine sum_le_sum_of_injOn f ?_ ?_ (fun _ u => termSplit (admIff.mp u) a) ?_
  · intro U u V v eq
    rw [←inv U u,←inv V v,eq]
  · intro z m
    obtain ⟨U,u,rfl⟩ := mem_image.mp m
    exact mem_product.mpr ⟨admIff.mpr (restrictGood (admIff.mp u) subset_union_left),
      admIff.mpr (restrictGood (admIff.mp u) subset_union_right)⟩
  exact fun _ _ _ => (mul_pos (tpos _ _ _) (tpos _ _ _)).le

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
    rw [prove_claim_11 A v f x i,not_not] at n
    obtain ⟨a,b,g,h,e⟩ := n
    have := (mem_Ioc.mp i).2
    exact ⟨a+b,⟨a,b,g,h,rfl⟩,e,by omega⟩
  rintro ⟨_,⟨a,b,i,j,rfl⟩,e,l⟩
  have t : x ∈ Ioc (F A) (F A+m A) := mem_Ioc.mpr ⟨by omega,by omega⟩
  exact mem_sdiff.mpr ⟨t,fun g => (prove_claim_11 A v f x t).mp g ⟨a,b,i,j,e⟩⟩

theorem strongSum (v : valid A) (f : F A < 2*m A) :
    strong A ↔ ¬∃ t, sums A t ∧ m A+t=F A := by
  have p : F A < F A+m A := by have := (mSpec A).1;omega
  have b : F A+m A ∈ Ioc (F A) (F A+m A) := mem_Ioc.mpr ⟨p,le_rfl⟩
  have t : F A+m A ∈ eff A ↔ primeGen A (F A+m A) := effIff.trans (and_iff_right p)
  rw [prove_claim_1 _ v,←t,prove_claim_11 A v f _ b]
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

theorem groupsLe {g e g' e' : ℤ} (a : g < 2*e) (b : g' < 2*e')
    (c : g-e=g'-e') (p : 0 < e') : groupSize g e ≤ groupSize g' e' := by
  let d := e'-e
  let group := fun i j : ℤ => (level i.toNat).filter fun A =>
    (A.card:ℤ)=i ∧ strong A ∧ (h A:ℤ)=j
  have move (A) (u : A ∈ group g e) :
      ∃ B ∈ group g' e', shifted A d B ∧ 0 < (m A:ℤ)+d := by
    obtain ⟨t,k,s,l⟩ := mem_filter.mp u
    have v := (memLevel.mp t).1
    have o : orderly A := ⟨s,by omega⟩
    have hb := effBound A
    have fb := prove_claim_6 A v o
    have la : 0 < (m A:ℤ)+d := by unfold d;omega
    have lt : (F A:ℤ) < 2*m A+d := by unfold d;omega
    obtain ⟨B,w,z⟩ := prove_claim_10 A d v lt
    obtain ⟨q,eq,y⟩ := shiftedBasic z la v w
    obtain ⟨s',y'⟩ := shiftedCounts z la v w (prove_claim_5 A v o) (by omega)
    refine ⟨B,mem_filter.mpr ⟨memLevel.mpr ⟨w,?_⟩,?_,s'.mp s,?_⟩,z,la⟩ <;> unfold d at * <;> omega
  choose! f hf using move
  refine card_le_card_of_injOn f (s:=group g e) (t:=group g' e') (fun _ m => (hf _ m).1) ?_
  have test (A) (u : A ∈ group g e) (x : ℕ) (pos : 0 < x) :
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

theorem sameSize {g e : ℕ} (l : e ≤ g) (a : g < 2*e) :
    groupSize g e = groupSize (2*(g:ℤ)-2*e+1) ((g:ℤ)-e+1) := by
  apply le_antisymm <;> apply groupsLe <;> omega

variable {r : ℕ}

theorem spacing (x y : ℕ) (l : x < y) (a : x % q.M = y % q.M) : x+q.M ≤ y := by
  have t := Nat.le_of_dvd (show 0 < y-x by omega) ((Nat.modEq_iff_dvd' l.le).mp a)
  omega

theorem stepUp (g : good q S U) (s : line q r ⊆ S)
    (xU : x ∈ U ∩ line q r) (yT : y ∈ line q r) (l : x < y) :
    x+q.M ∈ U ∩ line q r := by
  obtain ⟨u,i⟩ := mem_inter.mp xU
  obtain ⟨p,a⟩ := mem_filter.mp i
  obtain ⟨v,b⟩ := mem_filter.mp yT
  have h := spacing (q:=q) x y l (a.trans b.symm)
  have t : x+q.M ∈ line q r :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h.trans (mem_Icc.mp v).2⟩,(Nat.add_mod_right _ _).trans a⟩
  exact mem_inter.mpr ⟨g.2.2 x u (s t),t⟩

theorem axisD (g : good q S U) (s : line q r ⊆ S) (tt : S ⊆ Icc q.M q.f) :
    (D q U ∩ line q r).card=(U ∩ line q r).card-1 := by
  let J := U ∩ line q r
  have sub : D q U ∩ line q r ⊆ J :=
    inter_subset_inter (filter_subset _ _) (Subset.refl _)
  rcases J.eq_empty_or_nonempty with e|ne
  · have := card_le_card sub
    change _ = J.card-1
    rw [e,card_empty] at this ⊢
    omega
  let z := J.max' ne
  have b : z ∈ line q r := (mem_inter.mp (max'_mem J ne)).2
  have eq : D q U ∩ line q r = J.erase z := by
    ext x
    constructor
    · intro a
      refine mem_erase.mpr ⟨?_,sub a⟩
      rintro rfl
      obtain ⟨t,l⟩ := mem_inter.mp a
      obtain ⟨u,p⟩ := mem_filter.mp t
      have lb := (mem_Icc.mp (mem_filter.mp l).1).1
      have ub := (mem_Icc.mp (tt (g.1 p))).2
      have t : z+q.M ∈ J := mem_inter.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ub⟩,
        (Nat.add_mod_right _ _).trans (mem_filter.mp l).2⟩⟩
      exact (not_lt.mpr (le_max' J _ t)) (Nat.lt_add_of_pos_right q.pm)
    intro h
    obtain ⟨a,t⟩ := mem_erase.mp h
    have l : x < z := lt_of_le_of_ne (le_max' J x t) a
    have step := stepUp g s t b l
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp t).1,(mem_inter.mp step).1⟩,(mem_inter.mp t).2⟩
  rw [eq,card_erase_of_mem (max'_mem _ ne)]

theorem slabRange (q : Data) (r : ℕ) : slab q r ⊆ Icc q.M q.f :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem splitLine (u : U ⊆ slab q r) :
    U ∩ line q r ∪ U ∩ line q (dual q r) = U := by
  rw [←inter_union_distrib_left]
  exact inter_eq_left.mpr u

theorem lineSep (a : r ≠ dual q r) : Disjoint (line q r) (line q (dual q r)) :=
  disjoint_left.mpr fun _ x y => a ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)

theorem bothSize (a : r ≠ dual q r) (u : U ⊆ slab q r) :
    U.card=(U ∩ line q r).card+(U ∩ line q (dual q r)).card := by
  rw [←card_union_of_disjoint ((lineSep a).mono
    (inter_subset_right (s₁:=U)) (inter_subset_right (s₁:=U))),splitLine u]

theorem bothD (a : r ≠ dual q r) (g : good q (slab q r) U) :
    (D q U).card=((U ∩ line q r).card-1)+((U ∩ line q (dual q r)).card-1) := by
  rw [bothSize a (U:=D q U) ((filter_subset _ _).trans g.1),axisD g subset_union_left (slabRange q r),
    axisD g subset_union_right (slabRange q r)]

theorem prove_claim_18 : claim_18 := by
  intro q r _ a U g
  unfold joined signature len
  have : (U ∩ line q r).card ≤ (line q r).card := card_le_card inter_subset_right
  rw [bothD a g]
  dsimp
  omega

theorem mirror (l : r < q.M) (m : x ∈ line q r) : q.f+q.M-x ∈ line q (dual q r) := by
  obtain ⟨b,t⟩ := mem_filter.mp m
  obtain ⟨v,z⟩ := mem_Icc.mp b
  have mt : x ≡ r [MOD q.M] := by rw [Nat.ModEq,t,Nat.mod_eq_of_lt l]
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,Nat.ModEq.sub_left (by omega) (by omega) mt⟩

theorem dualDual (l : r < q.M) : dual q (dual q r)=r := by
  have e : dual q r ≡ q.f+q.M-r [MOD q.M] := by simp [Nat.ModEq,dual]
  have p : dual q r < q.M := Nat.mod_lt _ q.pm
  have t := Nat.ModEq.sub_left (show dual q r ≤ q.f+q.M by omega)
    (show q.f+q.M-r ≤ q.f+q.M by omega) e
  rw [Nat.sub_sub_self (show r ≤ q.f+q.M by omega),Nat.ModEq,Nat.mod_eq_of_lt l] at t
  exact t

theorem lineSize (l : r < q.M) : (line q r).card=(line q (dual q r)).card := by
  have back (x) (u : x ∈ line q (dual q r)) : q.f+q.M-x ∈ line q r := by
    simpa [dualDual l] using mirror (r:=dual q r) (Nat.mod_lt _ q.pm) u
  refine card_bij' (fun x _ => q.f+q.M-x) (fun x _ => q.f+q.M-x) (fun _ => mirror l)
    back ?_ ?_ <;> intro x m <;> have := (mem_Icc.mp (mem_filter.mp m).1).2 <;> omega

theorem halfLine (l : r < q.M) (g : good q S U) :
    (U ∩ line q r).card + (U ∩ line q (dual q r)).card ≤ len q r := by
  rw [len,lineSize l]
  have a : U ∩ line q (dual q r) ⊆ line q (dual q r) := inter_subset_right
  have sub : (U ∩ line q r).card ≤ (line q (dual q r) \ (U ∩ line q (dual q r))).card := by
    refine card_le_card_of_injOn (fun x => q.f+q.M-x) ?_ ?_
    · intro x t
      obtain ⟨b,h⟩ := mem_inter.mp t
      have := (mem_Icc.mp (mem_filter.mp h).1).2
      exact mem_sdiff.mpr ⟨mirror l h,fun u => g.2.1 x b _ (mem_inter.mp u).1 (by dsimp;omega)⟩
    intro x t y s e
    have := (mem_Icc.mp (mem_filter.mp (mem_inter.mp t).2).1).2
    have := (mem_Icc.mp (mem_filter.mp (mem_inter.mp s).2).1).2
    dsimp at e
    omega
  rw [card_sdiff_of_subset a] at sub
  have := card_le_card a
  omega

theorem upTail (g : good q S U) (s : line q r ⊆ S)
    (t : x ∈ U ∩ line q r) (v : y ∈ line q r) (l : x ≤ y) :
    y ∈ U ∩ line q r := by
  suffices ∀ k : ℕ, ∀ z ∈ U ∩ line q r, z ≤ y → y-z ≤ k → y ∈ U ∩ line q r from
    this _ x t l le_rfl
  intro k
  induction k with
  | zero =>
    intro z h a b
    rwa [show y=z by omega]
  | succ k ih =>
    intro z h a b
    rcases a.eq_or_lt with e|e
    · exact e ▸ h
    have p := q.pm
    have le := spacing (q:=q) z y e ((mem_filter.mp (mem_inter.mp h).2).2.trans
      (mem_filter.mp v).2.symm)
    exact ih _ (stepUp g s h v e) le (by omega)

theorem tailUnique {V : Gaps} (g : good q S U) (h : good q S V) (s : line q r ⊆ S)
    (e : (U ∩ line q r).card=(V ∩ line q r).card) :
    U ∩ line q r=V ∩ line q r := by
  by_cases p : U ∩ line q r ⊆ V ∩ line q r
  · exact eq_of_subset_of_card_le p e.ge
  obtain ⟨x,m,n⟩ := not_subset.mp p
  apply Eq.symm
  refine eq_of_subset_of_card_le ?_ e.le
  intro y a
  rcases le_total x y with l|l
  · exact upTail g s m (mem_inter.mp a).2 l
  exact (n (upTail h s a (mem_inter.mp m).2 l)).elim

theorem termBound (q : Data) (S U : Gaps) :
    term q S U ≤ phi^(D q U).card := by
  rw [term,←zpow_natCast]
  exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)

theorem sumAxis (s : slab q r=line q r) (l : r < q.M) (e : dual q r=r) :
    weight q (slab q r) ≤ ∑ i ∈ range (len q r/2+1), phi^(i-1) := by
  rw [s]
  unfold weight
  refine sum_le_sum_of_injOn card ?_ ?_ ?_ (fun _ _ _ => (pow_pos pp _).le)
  · intro U u V v eq
    have a := admIff.mp u
    have b := admIff.mp v
    simpa only [inter_eq_left.mpr a.1,inter_eq_left.mpr b.1] using
      tailUnique a b (Subset.refl _) (by rw [inter_eq_left.mpr a.1,inter_eq_left.mpr b.1];exact eq)
  · intro i w
    obtain ⟨U,u,rfl⟩ := mem_image.mp w
    have a := admIff.mp u
    have t := halfLine l a
    rw [e,inter_eq_left.mpr a.1] at t
    exact mem_range.mpr (by omega)
  intro U u
  have a := admIff.mp u
  have k := axisD a (Subset.refl _) (filter_subset _ _)
  have p : D q U ⊆ line q r := (show D q U ⊆ U from filter_subset _ _).trans a.1
  rw [inter_eq_left.mpr a.1,inter_eq_left.mpr p] at k
  exact (termBound _ _ _).trans_eq (congrArg (phi^·) k)

theorem phiBound : phi ≤ 1.618034 := by
  have e : phi^2=phi+1 := Real.goldenRatio_sq
  nlinarith [sq_nonneg (phi-1.618034)]

theorem oneLineBound (k : ℕ) :
    (∑ i ∈ range (k+1), phi^(i-1)) ≤ (2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.add_sub_cancel,pow_succ]
    have p := pow_le_pow_left₀ pp.le (show phi ≤ 2 by linarith [phiBound]) k
    linarith

theorem prove_claim_22 : claim_22 := by
  intro q r l a
  have s : slab q r=line q r := by simp [slab,←a]
  have size : (slab q r).card=len q r := by rw [s,len]
  refine ⟨size,(sumAxis s l a.symm).trans ((oneLineBound _).trans ?_)⟩
  rw [size]
  calc
    _ ≤ ((1.618:ℝ)^2)^(len q r/2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (1.618:ℝ)^len q r := by
      rw [←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

noncomputable def diag (n : ℕ) := ∑ k ∈ range (n+1), phi^(k-1+(n-k-1))
noncomputable def totals (n : ℕ) := ∑ i ∈ range (n+1), diag i

theorem diagForm (n : ℕ) : diag (n+2) = (2*phi+(n+1))*phi^n := by
  rw [diag,sum_range_succ,sum_range_succ']
  have e (i) (h : i ∈ range (n+1)) : i+1-1+(n+2-(i+1)-1)=n := by
    have := mem_range.mp h
    omega
  rw [sum_congr rfl (fun i h => congrArg (phi^·) (e i h)),sum_const,card_range,nsmul_eq_mul]
  simp [pow_succ]
  ring

theorem nextTotal (n : ℕ) : totals (n+1)=totals n+diag (n+1) := sum_range_succ _ _
theorem topTwo : totals 2=4+2*phi := by
  norm_num [totals,diag,sum_range_succ]
  ring
theorem topThree : totals 3=6+6*phi := by
  rw [nextTotal,topTwo,diagForm]
  push_cast
  linarith [show phi^2=phi+1 from Real.goldenRatio_sq]

theorem totalsGrowth (n : ℕ) : totals (n+3) ≤ 1.618^2*totals (n+2) := by
  induction n with
  | zero =>
    rw [topThree,topTwo]
    linarith [phiBound]
  | succ n ih =>
    have a : diag (n+3+1) ≤ 1.618^2 * diag (n+2+1) := by
      rw [diagForm (n+2),diagForm (n+1),pow_succ phi (n+1),mul_comm (phi^(n+1)),←mul_assoc,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_pos pp (n+1)).le
      push_cast
      nlinarith [show phi^2=phi+1 from Real.goldenRatio_sq,pp,phiBound,Nat.cast_nonneg (α:=ℝ) n,
        mul_le_mul_of_nonneg_right phiBound (Nat.cast_nonneg (α:=ℝ) n)]
    rw [nextTotal (n+3),nextTotal (n+2)]
    rw [nextTotal (n+2)] at ih
    linarith

theorem totalBound {n : ℕ} (h : 3 ≤ n) : totals n ≤ 0.8755*1.618^(2*n) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [topThree]
    linarith [phiBound]
  | succ k h ih =>
    have e : totals (k+1) ≤ 1.618^2*totals k := by
      simpa only [show k-2+3=k+1 by omega,show k-2+2=k by omega] using totalsGrowth (k-2)
    rw [mul_add,mul_one,pow_add]
    exact e.trans (by nlinarith)

abbrev Sizes := Σ _ : ℕ, ℕ
def sizes (q : Data) (r : ℕ) (U : Gaps) : Sizes :=
  ⟨(U ∩ line q r).card+(U ∩ line q (dual q r)).card,(U ∩ line q r).card⟩
noncomputable def amount (i : Sizes) := phi^(i.2-1+(i.1-i.2-1))

theorem sizeBound (a : r ≠ dual q r) (I : Finset Sizes)
    (allowed : ∀ U ∈ adm q S, good q (slab q r) U ∧ sizes q r U ∈ I) :
    weight q S ≤ ∑ i ∈ I, amount i := by
  unfold weight
  refine sum_le_sum_of_injOn (sizes q r) ?_ ?_ ?_ (fun _ _ _ => (pow_pos pp _).le)
  · intro U u V v eq
    have g := (allowed U u).1
    have h := (allowed V v).1
    have k := congrArg Sigma.fst eq
    have t : (U ∩ line q r).card=(V ∩ line q r).card :=
      congrArg (fun x : Sizes => x.2) eq
    simp only [sizes,t,add_right_inj] at k
    rw [←splitLine g.1,←splitLine h.1,tailUnique g h subset_union_left t,
      tailUnique g h subset_union_right k]
  · intro i v
    obtain ⟨U,u,rfl⟩ := mem_image.mp v
    exact (allowed U u).2
  intro U u
  apply (termBound q S U).trans_eq
  rw [bothD a (allowed U u).1]
  simp [amount,sizes]

theorem fullBound (l : r < q.M) (a : r ≠ dual q r) :
    weight q (slab q r) ≤ totals (len q r) := by
  unfold totals diag
  rw [sum_sigma']
  apply sizeBound a
  intro U u
  have g := admIff.mp u
  refine ⟨g,mem_sigma.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩
  · exact Nat.lt_succ_of_le (halfLine l g)
  simp [sizes]

theorem slabSize (l : r < q.M) (a : r ≠ dual q r) :
    (slab q r).card=2*len q r := by
  rw [slab,card_union_of_disjoint (lineSep a),←lineSize l,two_mul,len]

theorem prove_claim_20 : claim_20 := by
  intro q r l a n
  exact ⟨slabSize l a,(fullBound l a).trans (by rw [slabSize l a];exact totalBound n)⟩

theorem quotient (l : r < q.M) : len q r=(q.f-r)/q.M := by
  have p := q.pm
  have eq : (Icc 1 ((q.f-r)/q.M)).card=(line q r).card := by
    refine card_bij (fun i _ => r+q.M*i) ?_ ?_ ?_
    · intro i h
      obtain ⟨u,v⟩ := mem_Icc.mp h
      have z := (Nat.le_div_iff_mul_le p).mp v
      rw [mul_comm] at z
      have := Nat.mul_le_mul_left q.M u
      rw [mul_one] at this
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simp [Nat.mod_eq_of_lt l]⟩
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel e)
    intro x h
    obtain ⟨w,t⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_Icc.mp w
    have e := Nat.mod_add_div x q.M
    rw [t] at e
    have pos : 1 ≤ x/q.M := (Nat.le_div_iff_mul_le p).mpr (by omega)
    refine ⟨x/q.M,mem_Icc.mpr ⟨pos,(Nat.le_div_iff_mul_le p).mpr ?_⟩,e⟩
    rw [mul_comm]
    omega
  simpa [len,Nat.card_Icc] using eq.symm

theorem residue (l : r < q.M) (n : 0 < len q r) :
    q.f=r+q.M*(len q r)+dual q r := by
  rw [quotient l] at n ⊢
  have k := (Nat.le_div_iff_mul_le q.pm).mp n
  have e := Nat.mod_add_div (q.f-r) q.M
  rw [dual,show q.f+q.M-r=q.f-r+q.M by omega,Nat.add_mod_right]
  omega

theorem firstIn (l : r < q.M) (n : 0 < len q r) : r+q.M ∈ line q r := by
  rw [quotient l] at n
  have := (Nat.le_div_iff_mul_le q.pm).mp n
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(Nat.add_mod_right _ _).trans
    (Nat.mod_eq_of_lt l)⟩

noncomputable def capped (n b : ℕ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (i+1) with j < n ∧ i-j ≤ b, phi^(j-1+(i-j-1))

theorem cutBound (l : r < q.M) (a : r ≠ dual q r) (n : 0 < len q r)
    (s : S ⊆ slab q r) (hi : ∀ x ∈ slab q r, 2*q.M ≤ x → x ∈ S)
    (u : r+q.M ∉ S) {b : ℕ} (v : len q r ≤ b ∨ (dual q r+q.M ∉ S ∧ len q r ≤ b+1)) :
    weight q S ≤ capped (len q r) b := by
  unfold capped
  rw [sum_sigma']
  apply sizeBound a
  intro U h
  obtain ⟨t,g,e⟩ := admIff.mp h
  have j : good q (slab q r) U := by
    refine ⟨t.trans s,g,fun x p w => e _ p (hi _ w ?_)⟩
    have := (mem_Icc.mp (slabRange q r (s (t p)))).1
    omega
  have small {i} (f : i < q.M) (k : len q i=len q r) (m : i+q.M ∉ S) :
      (U ∩ line q i).card < len q r := by
    rw [←k,len]
    apply card_lt_card
    refine ⟨inter_subset_right,fun w => m (t (mem_inter.mp (w ?_)).1)⟩
    exact firstIn f (k.symm ▸ n)
  have c := small l rfl u
  have w : (U ∩ line q (dual q r)).card ≤ b := by
    rcases v with v|⟨v,k⟩
    · exact (halfLine l j).trans v |>.trans' (Nat.le_add_left _ _)
    have := small (i:=dual q r) (Nat.mod_lt _ q.pm) (lineSize l).symm v
    omega
  exact ⟨j,mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (halfLine l j)),
    mem_filter.mpr ⟨by simp [sizes],by simp [sizes,c,w]⟩⟩⟩

theorem lowerWeight (q : Data) (S : Gaps) : 1 ≤ weight q S := by
  have t : ∅ ∈ adm q S := admIff.mpr (by simp [good])
  simpa [weight,term,D,E] using single_le_sum (f:=term q S) (fun i _ => (tpos _ _ _).le) t

theorem prove_claim_19 : claim_19 := by
  intro q r l a
  let X := (slab q r).erase (r+q.M)
  let Y := X.erase (dual q r+q.M)
  have full := fullBound l a
  have size := slabSize l a
  have single (n : 0 < len q r) : weight q X ≤ capped (len q r) (len q r) :=
    cutBound l a n (erase_subset _ _) (fun _ p h => mem_erase.mpr ⟨by omega,p⟩)
      (notMem_erase _ _) (Or.inl le_rfl)
  have both (n : 0 < len q r) : weight q Y ≤ capped (len q r) (len q r-1) := by
    have d : dual q r < q.M := Nat.mod_lt _ q.pm
    exact cutBound l a n ((erase_subset _ _).trans (erase_subset _ _))
      (fun _ p h => mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,p⟩⟩)
      (fun p => notMem_erase _ _ (mem_of_mem_erase p)) (Or.inr ⟨notMem_erase _ _,by omega⟩)
  constructor
  · intro h
    have n : 0 < len q r := by omega
    have f := residue l n
    have x := single n
    have y := both n
    rw [h,mul_one] at f
    rw [h] at size full x y
    rw [size,show q.f-r=dual q r+q.M by omega]
    norm_num [totals,diag,capped,sum_filter,sum_range_succ] at full x y
    exact ⟨rfl,full,x,by norm_num,le_antisymm y (lowerWeight _ _),by norm_num⟩
  intro h
  have n : 0 < len q r := by omega
  have f := residue l n
  have x := single n
  have y := both n
  rw [h] at f size full x y
  rw [size,show q.f-q.M-r=dual q r+q.M by omega]
  rw [topTwo] at full
  norm_num [capped,sum_filter,sum_range_succ] at x y
  exact ⟨rfl,full,by linarith [phiBound],x.trans (by linarith),by linarith [phiBound],
    y,by norm_num⟩

theorem inSteps {i : ℕ} (t : i < steps q r) : r+2*(i*q.d) < dual q r := by
  have p := q.pd
  have k := (Nat.le_div_iff_mul_le (show 0 < 2*q.d by omega)).mp t
  change (i+1)*(2*q.d) ≤ dual q r-r+2*q.d-1 at k
  rw [show (i+1)*(2*q.d)=2*(i*q.d)+2*q.d by ring] at k
  omega

theorem stepData (l : r < q.M) (n : 0 < len q r) {i : ℕ} (t : i < steps q r) :
    r+i*q.d < q.M ∧ dual q (r+i*q.d)=dual q r-i*q.d ∧ len q (r+i*q.d)=len q r := by
  have f := residue l n
  have a := inSteps t
  have b : dual q r < q.M := Nat.mod_lt _ q.pm
  have le : dual q r-i*q.d < q.M := by omega
  have e : q.f-(r+i*q.d)=(dual q r-i*q.d)+q.M*len q r := by omega
  have p : r+i*q.d < q.M := by omega
  refine ⟨p,?_,?_⟩
  · rw [dual,show q.f+q.M-(r+i*q.d)=q.f-(r+i*q.d)+q.M by omega,e,Nat.add_mod_right]
    simp [Nat.mod_eq_of_lt le]
  rw [quotient p,e,Nat.add_mul_div_left _ _ q.pm,Nat.div_eq_of_lt le,zero_add]

theorem slabMod (t : x ∈ slab q r) : x%q.M=r ∨ x%q.M=dual q r := by
  rcases mem_union.mp t with a|b
  · exact Or.inl (mem_filter.mp a).2
  exact Or.inr (mem_filter.mp b).2

theorem mirrorSlab (l : r < q.M) (p : x ∈ slab q r) : q.f+q.M-x ∈ slab q r := by
  rcases mem_union.mp p with a|a
  · exact mem_union_right _ (mirror l a)
  exact mem_union_left _ (by simpa [dualDual l] using mirror (r:=dual q r) (Nat.mod_lt _ q.pm) a)

theorem apartSlabs (l : r < q.M) (n : 0 < len q r) {i j : ℕ}
    (a : i < j) (b : j < steps q r) :
    apart q (slab q (r+i*q.d)) (slab q (r+j*q.d)) := by
  have p := (stepData l n (a.trans b)).2.1
  have h := (stepData l n b).2.1
  have := inSteps b
  have := Nat.mul_lt_mul_of_pos_right a q.pd
  intro x m y t
  have := slabMod m
  have := slabMod t
  omega

theorem weightZero (q : Data) : weight q ∅=1 := by
  have a : adm q ∅={∅} := by ext U;rw [admIff,mem_singleton];simp [good];rintro rfl;simp
  simp [weight,a,term,D,E]

theorem prove_claim_21 : claim_21 := by
  intro q r l _ n
  have p : 0 < len q r := by omega
  let S := fun i => slab q (r+i*q.d)
  have z (i : ℕ) : 0 ∉ S i := by
    intro h
    exact (not_lt.mpr (mem_Icc.mp (slabRange q _ h)).1) q.pm
  suffices ∀ k ≤ steps q r, weight q ((range k).biUnion S) ≤
      1.618^((range k).biUnion S).card from this _ le_rfl
  intro k
  induction k with
  | zero => simp [weightZero]
  | succ k ih =>
    intro v
    rw [range_add_one,biUnion_insert,union_comm]
    let A := (range k).biUnion S
    have a : apart q A (S k) := by
      intro x h y j
      obtain ⟨i,m,t⟩ := mem_biUnion.mp h
      exact apartSlabs l p (mem_range.mp m) v x t y j
    have u : 0 ∉ A := by
      intro g
      obtain ⟨i,_,b⟩ := mem_biUnion.mp g
      exact z i b
    have dis : Disjoint A (S k) := disjoint_left.mpr fun _ b c => a _ b _ c rfl
    obtain ⟨b,t,e⟩ := stepData l p (show k < steps q r from v)
    have no (x) (i : x ∈ A) (y) (j : y ∈ S k) (h : x+y=q.f+q.M) : False :=
      disjoint_left.mp dis i (by rw [show x=q.f+q.M-y by omega];exact mirrorSlab b j)
    apply (prove_claim_17 q A (S k) u (z k) no a).trans
    rw [card_union_of_disjoint dis,pow_add]
    have ne : r+k*q.d ≠ dual q (r+k*q.d) := by have := inSteps (show k < steps q r from v);omega
    have le : weight q (S k) ≤ 1.618^(S k).card :=
      (prove_claim_20 q _ b ne (e.symm ▸ n)).2.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact mul_le_mul (ih (by omega)) le ((by norm_num : (0:ℝ) ≤ 1).trans (lowerWeight _ _))
      (by positivity)

theorem ordinaryRange {u f : ℕ} (l : f < u) (a : A ∈ fixedMF u f) :
    u=f+1 ∧ A=Icc 1 f ∧ h A=u := by
  obtain ⟨t,_,_,k,b⟩ := mem_filter.mp a
  have z := (mSpec A).2.1
  have eq : u=f+1 := by omega
  refine ⟨eq,Subset.antisymm (mem_powerset.mp t) ?_,?_⟩
  · intro x i
    obtain ⟨p,w⟩ := mem_Icc.mp i
    exact by_contra fun e => by have := mLe p e;omega
  have e : eff A=Ioc (F A) (F A+m A) := by
    refine Subset.antisymm (filter_subset _ _) fun x i => ?_
    obtain ⟨p,w⟩ := mem_Ioc.mp i
    refine effIff.mpr ⟨p,by omega,notGap p,?_⟩
    intro x y i j a b
    have := mLe i a
    have := mLe j b
    omega
  simp [h,e,Nat.card_Ioc,k]

theorem exceptionWeight {u f : ℕ} (l : f < u) (ne : (fixedMF u f).Nonempty) :
    (∑ A ∈ fixedMF u f, phi^((h A:ℤ)-A.card))=phi := by
  obtain ⟨A,a⟩ := ne
  have s : fixedMF u f={A} := by
    ext B
    rw [mem_singleton]
    exact ⟨fun b => (ordinaryRange l b).2.1.trans (ordinaryRange l a).2.1.symm,fun e => e.symm ▸ a⟩
  obtain ⟨k,b,c⟩ := ordinaryRange l a
  rw [s,sum_singleton,c,b,Nat.card_Icc,show (u:ℤ)-↑(f+1-1:ℕ)=1 by omega,zpow_one]

theorem nonemptyEx : {1} ∈ fixedMF 2 1 := by
  exact mem_filter.mpr ⟨mem_powerset.mpr (by decide),ordinary.1,ordinary.2.2,by decide,by decide⟩

end Audit.A8337
