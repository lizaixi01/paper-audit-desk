import Audit.A4877
import Audit.A4877s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5064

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

theorem three (C : CircGroup A) (a b c : A) :
    ∃ (Z : Type v) (_ : Group Z) (D : CircGroup Z) (e : PairMap D C)
      (x y z : Z), e.val x = a ∧ e.val y = b ∧ e.val z = c := by
  obtain ⟨Z,g,D,e,s⟩ := subPair.{u,v} C {a,b,c} (by simp)
  obtain ⟨x,h⟩ := s (show a ∈ ({a,b,c} : Set A) by simp)
  obtain ⟨y,j⟩ := s (show b ∈ ({a,b,c} : Set A) by simp)
  obtain ⟨z,k⟩ := s (show c ∈ ({a,b,c} : Set A) by simp)
  exact ⟨Z,g,D,e,x,y,z,h,j,k⟩

variable {S : SkewLeftBrace A} {T : SkewLeftBrace Y}

def TestAt (S : SkewLeftBrace A) (a b : A) : Prop :=
  S.omul a b = a * b ∧ b * S.omul b a = S.omul b a * b

theorem byTest {a : A} : a ∈ Soc S ↔ ∀ b, TestAt S a b :=
  ⟨fun h b => ⟨h.1 b,h.2 b⟩, fun h => ⟨fun b => (h b).1,fun b => (h b).2⟩⟩

theorem PairMap.test (e : PairMap T.toCircGroup S.toCircGroup) (x y : Y) :
    TestAt T x y ↔ TestAt S (e.val x) (e.val y) := by
  unfold TestAt
  simp only [← e.inj.eq_iff (a := T.omul x y) (b := x*y),
    ← e.inj.eq_iff (a := y * T.omul y x) (b := T.omul y x * y),e.omul,e.mul]

theorem PairMap.restrictSoc (e : PairMap T.toCircGroup S.toCircGroup) {x : Y}
    (p : e.val x ∈ Soc S) : x ∈ Soc T :=
  byTest.mpr fun y => (e.test x y).mpr (byTest.mp p (e.val y))

theorem transfer (h : claim_6.{u}) : claim_6.{v} := by
  intro A G S
  have cent : ∀ a ∈ Soc S, ∀ b, a * b = b * a := by
    intro a ha b
    obtain ⟨Z,g,D,e,x,y,_,rfl,rfl,_⟩ := three.{v,u} S.toCircGroup a b b
    let T : SkewLeftBrace Z := ⟨D,e.brace S.compat⟩
    have hx := PairMap.restrictSoc (T:=T) (S:=S) e ha
    simpa only [e.mul] using congrArg e.val ((h Z T).2 x hx y)
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,cent⟩
  · apply byTest.mpr
    intro b
    obtain ⟨Z,g,D,e,z,_,_,rfl,_⟩ := three.{v,u} S.toCircGroup b b b
    let T : SkewLeftBrace Z := ⟨D,e.brace S.compat⟩
    have q := (PairMap.test (T:=T) (S:=S) e D.oone z).mp (byTest.mp (h Z T).1.1.1 z)
    rwa [e.oone] at q
  · intro a c ha hc
    apply byTest.mpr
    intro b
    obtain ⟨Z,g,D,e,x,y,z,rfl,rfl,rfl⟩ := three.{v,u} S.toCircGroup a c b
    let T : SkewLeftBrace Z := ⟨D,e.brace S.compat⟩
    have k := (h Z T).1.1.2.1 x y (PairMap.restrictSoc (T:=T) (S:=S) e ha)
      (PairMap.restrictSoc (T:=T) (S:=S) e hc)
    have q := (PairMap.test (T:=T) (S:=S) e (D.omul x y) z).mp (byTest.mp k z)
    rwa [e.omul] at q
  · intro a ha
    apply byTest.mpr
    intro b
    obtain ⟨Z,g,D,e,x,z,_,rfl,rfl,_⟩ := three.{v,u} S.toCircGroup a b b
    let T : SkewLeftBrace Z := ⟨D,e.brace S.compat⟩
    have k := (h Z T).1.1.2.2.1 x (PairMap.restrictSoc (T:=T) (S:=S) e ha)
    have q := (PairMap.test (T:=T) (S:=S) e (D.oinv x) z).mp (byTest.mp k z)
    rwa [e.oinv] at q
  · intro a c hc
    apply byTest.mpr
    intro b
    obtain ⟨Z,g,D,e,x,y,z,rfl,rfl,rfl⟩ := three.{v,u} S.toCircGroup a c b
    let T : SkewLeftBrace Z := ⟨D,e.brace S.compat⟩
    have k := (h Z T).1.1.2.2.2 x y (PairMap.restrictSoc (T:=T) (S:=S) e hc)
    have q := (PairMap.test (T:=T) (S:=S) e (D.omul (D.omul x y) (D.oinv x)) z).mp
      (byTest.mp k z)
    rwa [e.omul,e.omul,e.oinv] at q
  · intro a
    exact ⟨fun x hx => ⟨x,hx,cent x hx a⟩,fun x hx => ⟨x,hx,(cent x hx a).symm⟩⟩
  intro a c hc
  apply byTest.mpr
  intro b
  obtain ⟨Z,g,D,e,x,y,z,rfl,rfl,rfl⟩ := three.{v,u} S.toCircGroup a c b
  let T : SkewLeftBrace Z := ⟨D,e.brace S.compat⟩
  have k := (h Z T).1.2.2 x y (PairMap.restrictSoc (T:=T) (S:=S) e hc)
  have q := (PairMap.test (T:=T) (S:=S) e (lamG D x y) z).mp (byTest.mp k z)
  rwa [e.lam] at q

open Audit.A4877s6

theorem cmpIdeals {X : Type} [G : Group X] (P : SkewLeftBrace X) (I : Set X) :
    IsIdeal P I ↔ ideal G (asGroup P.toCircGroup) I := by
  constructor
  · rintro ⟨⟨a,b,c,d⟩,m,k⟩
    refine ⟨⟨a,c,fun x hx y hy => b x y hx hy,d⟩,?_,fun x y hy => k x y hy⟩
    intro x
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,t⟩ := (m x).1 y hy
      exact ⟨z,hz,t.symm⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,t⟩ := (m x).2 y hy
    exact ⟨z,hz,t.symm⟩
  rintro ⟨⟨a,c,b,d⟩,m,k⟩
  refine ⟨⟨a,fun x y hx hy => b x hx y hy,c,d⟩,?_,fun x y hy => k x hy⟩
  intro x
  constructor
  · intro y hy
    obtain ⟨z,hz,t⟩ := (m x).le (Set.mem_image_of_mem _ hy)
    exact ⟨z,hz,t.symm⟩
  intro y hy
  obtain ⟨z,hz,t⟩ := (m x).ge (Set.mem_image_of_mem _ hy)
  exact ⟨z,hz,t.symm⟩

theorem cmpSoc {X : Type} [G : Group X] (P : SkewLeftBrace X) :
    Soc P = soc G (asGroup P.toCircGroup) :=
  Set.ext fun _ => byTest

theorem common : claim_6.{0} ↔ Audit.A4877s6.claim_1 := by
  constructor
  · intro h X G C f
    let _ := G
    let P : SkewLeftBrace X := ⟨asCirc C,f⟩
    obtain ⟨q,k⟩ := h X P
    have s : Soc P = soc G C := cmpSoc P
    rw [← s]
    exact ⟨(cmpIdeals P _).mp q,k⟩
  intro h X G P
  obtain ⟨q,k⟩ := h X G (asGroup P.toCircGroup) P.compat
  rw [← cmpSoc P] at q k
  exact ⟨(cmpIdeals P _).mpr q,k⟩

theorem solution : Audit.A4877.claim_6.{w} ↔ Audit.A4877s6.claim_1 :=
  (show Audit.A4877.claim_6.{w} ↔ Audit.A4877.claim_6.{0} from ⟨transfer,transfer⟩).trans common

end Sub.S5064
