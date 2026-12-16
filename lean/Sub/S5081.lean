import Audit.A4877
import Audit.A4877s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5081

open Audit.A4877

universe u v w

variable {A : Type u} {Y : Type v}

def asCirc (D : Group A) : CircGroup A := by
  letI := D
  exact ⟨(· * ·),1,Inv.inv,mul_assoc,one_mul,mul_one,inv_mul_cancel,mul_inv_cancel⟩

abbrev asGroup (C : CircGroup A) : Group A :=
  letI : Mul A := ⟨C.omul⟩
  letI : One A := ⟨C.oone⟩
  letI : Inv A := ⟨C.oinv⟩
  Group.ofLeftAxioms C.omul_assoc C.oone_omul C.oinv_omul

variable [Group A] [Group Y] {B : CircGroup A} {C : CircGroup Y}

structure PairMap (C : CircGroup Y) (B : CircGroup A) where
  val : Y → A
  inj : Function.Injective val
  one : val 1 = 1
  mul : ∀ a b, val (a*b) = val a * val b
  inv : ∀ a, val (a⁻¹) = (val a)⁻¹
  oone : val C.oone = B.oone
  omul : ∀ a b, val (C.omul a b) = B.omul (val a) (val b)
  oinv : ∀ a, val (C.oinv a) = B.oinv (val a)

theorem PairMap.brace (e : PairMap C B) (p : IsBrace B) : IsBrace C := by
  intro x y z
  apply e.inj
  simp only [e.omul,e.mul,e.inv,p _ _ _]

theorem PairMap.lam (e : PairMap C B) (x y : Y) :
    e.val (lamG C x y) = lamG B (e.val x) (e.val y) := by
  simp only [lamG,e.mul,e.inv,e.omul]

def buildSet (C : CircGroup A) (S : Set A) : ℕ → Set A
  | 0 => insert (1 : A) (insert C.oone S)
  | n+1 =>
    let T := buildSet C S n
    T ∪ (Inv.inv '' T ∪ C.oinv '' T) ∪ (Set.image2 (· * ·) T T ∪ Set.image2 C.omul T T)

theorem buildMono (C : CircGroup A) (S : Set A) : Monotone (buildSet C S) :=
  monotone_nat_of_le_succ fun n x i => by
    rw [buildSet]
    exact Or.inl (.inl i)

theorem buildCount (C : CircGroup A) (S : Set A) (hs : S.Countable) (n : ℕ) :
    (buildSet C S n).Countable := by
  induction n with
  | zero => exact (hs.insert _).insert _
  | succ n ih =>
    rw [buildSet]
    exact (ih.union ((ih.image _).union (ih.image _))).union
      ((ih.image2 ih _).union (ih.image2 ih _))

theorem subPair (C : CircGroup A) (S : Set A) (hs : S.Countable) :
    ∃ (Z : Type v) (_ : Group Z) (D : CircGroup Z) (e : PairMap D C), S ⊆ Set.range e.val := by
  let R := buildSet C S
  let U := ⋃ n, R n
  have hc : U.Countable := Set.countable_iUnion (buildCount C S hs)
  let : Countable U := hc.to_subtype
  let : Small.{v} U := Countable.toSmall _
  let Z := Shrink.{v} U
  let l : Z ≃ U := (equivShrink U).symm
  let j : Z → A := fun x => (l x).val
  have h : Function.Injective j := Subtype.val_injective.comp l.injective
  have init : R 0 ⊆ U := Set.subset_iUnion R 0
  have unit : (1 : A) ∈ U := init (Or.inl rfl)
  have dot : C.oone ∈ U := init (Or.inr (.inl rfl))
  have both (x y : Z) : ∃ n, j x ∈ R n ∧ j y ∈ R n := by
    obtain ⟨i,a⟩ := Set.mem_iUnion.mp (show j x ∈ U from (l x).property)
    obtain ⟨k,b⟩ := Set.mem_iUnion.mp (show j y ∈ U from (l y).property)
    exact ⟨max i k,buildMono C S (le_max_left _ _) a,buildMono C S (le_max_right _ _) b⟩
  have step (n : ℕ) (x y : Z) (a : j x ∈ R n) (b : j y ∈ R n) :
      (j x)⁻¹ ∈ U ∧ C.oinv (j x) ∈ U ∧ j x * j y ∈ U ∧ C.omul (j x) (j y) ∈ U := by
    have d := Set.subset_iUnion R (n+1)
    have t : R (n+1) = _ := buildSet.eq_2 C S n
    rw [t] at d
    exact ⟨d (.inl (.inr (.inl ⟨_,a,rfl⟩))), d (.inl (.inr (.inr ⟨_,a,rfl⟩))),
      d (.inr (.inl ⟨_,a,_,b,rfl⟩)),d (.inr (.inr ⟨_,a,_,b,rfl⟩))⟩
  have closed (x y : Z) :
      (j x)⁻¹ ∈ U ∧ C.oinv (j x) ∈ U ∧ j x * j y ∈ U ∧ C.omul (j x) (j y) ∈ U := by
    obtain ⟨n,a,b⟩ := both x y
    exact step n x y a b
  have ret (x : A) (hx : x ∈ U) : j (l.symm ⟨x,hx⟩) = x :=
    congrArg Subtype.val (l.apply_symm_apply _)
  let : Mul Z := ⟨fun x y => l.symm ⟨j x*j y,(closed x y).2.2.1⟩⟩
  let : Inv Z := ⟨fun x => l.symm ⟨(j x)⁻¹,(closed x x).1⟩⟩
  let : One Z := ⟨l.symm ⟨1,unit⟩⟩
  have m (x y : Z) : j (x*y) = j x * j y := ret _ (closed x y).2.2.1
  have i (x : Z) : j (x⁻¹) = (j x)⁻¹ := ret _ (closed x x).1
  have u : j 1 = 1 := ret _ unit
  let : Group Z := Group.ofLeftAxioms
    (by intros;apply h;simp only [m,mul_assoc])
    (by intro;apply h;rw [m,u,one_mul]) (by intro;apply h;rw [m,i,u,inv_mul_cancel])
  let op := fun x y => l.symm (⟨C.omul (j x) (j y),(closed x y).2.2.2⟩ : U)
  let iv := fun x => l.symm (⟨C.oinv (j x),(closed x x).2.1⟩ : U)
  let one := l.symm (⟨C.oone,dot⟩ : U)
  have mo (x y : Z) : j (op x y) = C.omul (j x) (j y) := ret _ (closed x y).2.2.2
  have io (x : Z) : j (iv x) = C.oinv (j x) := ret _ (closed x x).2.1
  have uo : j one = C.oone := ret _ dot
  let D : CircGroup Z := ⟨op,one,iv,
    by intros;apply h;simp only [mo,C.omul_assoc],
    by intro;apply h;rw [mo,uo,C.oone_omul], by intro;apply h;rw [mo,uo,C.omul_oone],
    by intro;apply h;rw [mo,io,uo,C.oinv_omul], by intro;apply h;rw [mo,io,uo,C.omul_oinv]⟩
  refine ⟨Z,inferInstance,D,⟨j,h,u,m,i,uo,mo,io⟩,?_⟩
  intro x hx
  exact ⟨_,ret x (init (.inr (.inr hx)))⟩

theorem four (P : SkewLeftBrace A) (a b c d : A) :
    ∃ (Z : Type v) (_ : Group Z) (Q : SkewLeftBrace Z) (e : PairMap Q.toCircGroup P.toCircGroup)
      (x y z t : Z), e.val x = a ∧ e.val y = b ∧ e.val z = c ∧ e.val t = d := by
  obtain ⟨Z,g,D,e,s⟩ := subPair.{u,v} P.toCircGroup {a,b,c,d} (by simp)
  obtain ⟨x,h⟩ := s (show a ∈ ({a,b,c,d} : Set A) by simp)
  obtain ⟨y,i⟩ := s (show b ∈ ({a,b,c,d} : Set A) by simp)
  obtain ⟨z,j⟩ := s (show c ∈ ({a,b,c,d} : Set A) by simp)
  obtain ⟨t,k⟩ := s (show d ∈ ({a,b,c,d} : Set A) by simp)
  exact ⟨Z,g,⟨D,e.brace P.compat⟩,e,x,y,z,t,h,i,j,k⟩

def pairs {X : Type u} {W : Type v} (j : X → W) (p : X × X) := (j p.1,j p.2)
def triples {X : Type u} {W : Type v} (j : X → W) (p : X × X × X) := (j p.1,j p.2.1,j p.2.2)

theorem pairInj {X : Type u} {W : Type v} {j : X → W} (k : Function.Injective j) :
    Function.Injective (pairs j) := fun _ _ h =>
  Prod.ext (k (congrArg Prod.fst h)) (k (congrArg Prod.snd h))

theorem rhoMap {P : SkewLeftBrace A} {Q : SkewLeftBrace Y}
    (e : PairMap Q.toCircGroup P.toCircGroup) (p : Y × Y) :
    pairs e.val (rho Q p) = rho P (pairs e.val p) := by
  simp only [pairs,rho,lamInv,e.omul,e.oinv,e.lam,e.inv,e.mul]

theorem extendND {X : Type v} (r : X × X → X × X)
    (loc : ∀ a b c d : X, ∃ (Z : Type u) (s : Z × Z → Z × Z) (j : Z → X) (x y z t : Z),
      j x = a ∧ j y = b ∧ j z = c ∧ j t = d ∧ Function.Injective j ∧
      (∀ p, pairs j (s p) = r (pairs j p)) ∧ IsNDSolution s) : IsNDSolution r := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨Z,s,j,x,y,z,t,rfl,rfl,rfl,rfl,k,m,q⟩ := loc a b c d
    exact congrArg (pairs j) (q.1.1 (pairInj k (by rw [m,m];exact h)) :
      (x,y) = (z,t))
  · rintro ⟨a,b⟩
    obtain ⟨Z,s,j,x,y,_,_,rfl,rfl,_,_,_,m,q⟩ := loc a b b b
    obtain ⟨p,hp⟩ := q.1.2 (x,y)
    exact ⟨pairs j p,(m p).symm.trans (congrArg (pairs j) hp)⟩
  · intro a
    constructor
    · intro b c h
      obtain ⟨Z,s,j,x,y,z,_,rfl,rfl,rfl,_,k,m,q⟩ := loc a b c c
      exact congrArg j ((q.2.1 x).1 (k ((congrArg Prod.fst (m (x,y))).trans
        (h.trans (congrArg Prod.fst (m (x,z))).symm))) : y = z)
    intro b
    obtain ⟨Z,s,j,x,y,_,_,rfl,rfl,_,_,_,m,q⟩ := loc a b b b
    obtain ⟨z,hz⟩ := (q.2.1 x).2 y
    exact ⟨j z,(congrArg Prod.fst (m (x,z))).symm.trans (congrArg j hz)⟩
  · intro a
    constructor
    · intro b c h
      obtain ⟨Z,s,j,x,y,z,_,rfl,rfl,rfl,_,k,m,q⟩ := loc a b c c
      exact congrArg j ((q.2.2.1 x).1 (k ((congrArg Prod.snd (m (y,x))).trans
        (h.trans (congrArg Prod.snd (m (z,x))).symm))) : y = z)
    intro b
    obtain ⟨Z,s,j,x,y,_,_,rfl,rfl,_,_,_,m,q⟩ := loc a b b b
    obtain ⟨z,hz⟩ := (q.2.2.1 x).2 y
    exact ⟨j z,(congrArg Prod.snd (m (z,x))).symm.trans (congrArg j hz)⟩
  rintro ⟨a,b,c⟩
  obtain ⟨Z,s,j,x,y,z,_,rfl,rfl,rfl,_,_,m,q⟩ := loc a b c c
  have m₁ (p : Z × Z × Z) : triples j (lift12 s p) = lift12 r (triples j p) :=
    congrArg (fun x : X × X => (x.1,x.2,j p.2.2)) (m (p.1,p.2.1))
  have m₂ (p : Z × Z × Z) : triples j (lift23 s p) = lift23 r (triples j p) :=
    Prod.ext rfl (m p.2)
  have e := congrArg (triples j) (q.2.2.2 (x,y,z))
  rw [m₁,m₂,m₁,m₂,m₁,m₂] at e
  exact e

def ClosedInput (P : SkewLeftBrace A) (X : Set A) :=
  ∀ x ∈ X, ∀ a b, b * lamG P.toCircGroup a x * b⁻¹ ∈ X

theorem pullClosed {P : SkewLeftBrace A} {Q : SkewLeftBrace Y} {X : Set A}
    (h : ClosedInput P X) (e : PairMap Q.toCircGroup P.toCircGroup) :
    ClosedInput Q (e.val ⁻¹' X) := by
  intro x hx a b
  change e.val (b * lamG _ a x * b⁻¹) ∈ X
  rw [e.mul,e.mul,e.inv,e.lam]
  exact h _ hx _ _

theorem transfer (h : claim_8.{u}) : claim_8.{v} := by
  intro A G P X k
  have cls (a b : X) : (rho P (a.val,b.val)).1 ∈ X ∧ (rho P (a.val,b.val)).2 ∈ X := by
    obtain ⟨Z,g,Q,e,x,y,_,_,i,j,_⟩ := four.{v,u} P a.val b.val b.val b.val
    let U := e.val ⁻¹' X
    let x' : U := ⟨x,show e.val x ∈ X from i.symm ▸ a.property⟩
    let y' : U := ⟨y,show e.val y ∈ X from j.symm ▸ b.property⟩
    obtain ⟨s,_,m⟩ := h Z Q U (pullClosed (Q:=Q) (P:=P) k e)
    have p : (rho Q (x,y)).1 ∈ U ∧ (rho Q (x,y)).2 ∈ U := by
      obtain ⟨a₁,a₂⟩ := m (x',y')
      exact ⟨a₁ ▸ (s (x',y')).1.property,a₂ ▸ (s (x',y')).2.property⟩
    rw [← i,← j]
    change (rho P (pairs e.val (x,y))).1 ∈ X ∧ (rho P (pairs e.val (x,y))).2 ∈ X
    rw [← rhoMap (Q:=Q) (P:=P) e]
    exact p
  let r : X × X → X × X := fun p =>
    (⟨_,(cls p.1 p.2).1⟩,⟨_,(cls p.1 p.2).2⟩)
  refine ⟨r,?_,fun p => ⟨rfl,rfl⟩⟩
  apply extendND.{u,v}
  intro a b c d
  obtain ⟨Z,g,Q,e,x,y,z,t,i,j,l,m⟩ := four.{v,u} P a.val b.val c.val d.val
  let U := e.val ⁻¹' X
  obtain ⟨s,q,n⟩ := h Z Q U (pullClosed (Q:=Q) (P:=P) k e)
  let f : U → X := fun p => ⟨e.val p.val,p.property⟩
  refine ⟨U,s,f,⟨x,show e.val x ∈ X from i.symm ▸ a.property⟩,
    ⟨y,show e.val y ∈ X from j.symm ▸ b.property⟩,
    ⟨z,show e.val z ∈ X from l.symm ▸ c.property⟩,
    ⟨t,show e.val t ∈ X from m.symm ▸ d.property⟩,
    Subtype.ext i,Subtype.ext j,Subtype.ext l,Subtype.ext m,?_,?_,q⟩
  · intro a b eq
    exact Subtype.ext (e.inj (congrArg Subtype.val eq))
  intro p
  have w := rhoMap (Q:=Q) (P:=P) e (p.1.val,p.2.val)
  exact Prod.ext
    (Subtype.ext ((congrArg e.val (n p).1).trans (congrArg Prod.fst w)))
    (Subtype.ext ((congrArg e.val (n p).2).trans (congrArg Prod.snd w)))

theorem common : claim_8.{0} ↔ Audit.A4877s8.claim_1 := by
  constructor
  · intro h A D C p X k
    let _ := D
    obtain ⟨r,⟨i,j,l,m⟩,w⟩ := h A ⟨asCirc C,p⟩ X k
    exact ⟨r,fun t => Prod.ext (w t).1 (w t).2,i,m,fun x => ⟨j x,l x⟩⟩
  intro h A G P X k
  obtain ⟨r,w,i,m,z⟩ := h A G (asGroup P.toCircGroup) P.compat X k
  exact ⟨r,⟨i,fun x => (z x).1,fun x => (z x).2,m⟩,fun p =>
    ⟨congrArg Prod.fst (w p),congrArg Prod.snd (w p)⟩⟩

theorem solution : Audit.A4877.claim_8.{w} ↔ Audit.A4877s8.claim_1 :=
  (show Audit.A4877.claim_8.{w} ↔ Audit.A4877.claim_8.{0} from ⟨transfer,transfer⟩).trans common

end Sub.S5081
