import Mathlib
import Audit.A4907
import Audit.A4907s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8054

open Audit.A4907
open Audit.A4907s20
open scoped Classical
variable {L : Type} [Lattice L] [BoundedOrder L] {e : L} {T : L → L → L}

omit [BoundedOrder L] in
theorem neutralLink {p : L → Prop} (he : p e) :
    Neutral {x | p x} e T ↔ combineOn p e T := by
  constructor
  · intro h
    refine ⟨h.unit,fun x y hx hy => h.mul x hx y hy,fun x y hx hy => h.comm x hx y hy,
      fun x y z hx hy hz => h.assoc x hx y hy z hz,?_⟩
    intro a b c d ha hb hc hd l r
    exact (h.incL ha hc hb l).trans (h.inc c hc b hb d hd r)
  rintro ⟨u,cl,comm,assoc,mono⟩
  exact ⟨⟨⟨fun x hx y hy => cl x y hx hy,fun x hx y hy => comm x y hx hy,
    fun x hx y hy z hz => assoc x y z hx hy hz⟩,
    fun x hx y hy z hz hyz => mono x y x z hx hy hx hz le_rfl hyz⟩, he,u⟩

theorem collapse {I : L → L} (he : middle e) (T : L → L → L) (x y : L) :
    floorCon e T id I x y = fromInside e T I x y := by
  change (if x = ⊥ ∨ y = ⊥ then ⊥
    else if x ≤ e then
      (if y ≤ e then T x y else if x = e then y else
        if y = ⊤ then ⊤ else (if e ≤ y then y else I y) ⊔ (y ⊓ e))
    else if y ≤ e then (if y = e then x else
        if x = ⊤ then ⊤ else (if e ≤ x then x else I x) ⊔ (x ⊓ e))
    else ⊤) = _
  unfold fromInside hi lo separate
  have h0 := he.1
  have h1 := he.2
  have fx : x ⊔ (x ⊓ e) = x := sup_inf_self
  have fy : y ⊔ (y ⊓ e) = y := sup_inf_self
  simp only [lt_iff_le_and_ne,bot_le,le_top,true_and]
  have xp : x = ⊥ → x ≤ e := by rintro rfl;exact bot_le
  have yp : y = ⊥ → y ≤ e := by rintro rfl;exact bot_le
  have xt : x = ⊤ → e ≤ x := by rintro rfl;exact le_top
  have yt : y = ⊤ → e ≤ y := by rintro rfl;exact le_top
  have xm := @le_antisymm L _ x e
  have ym := @le_antisymm L _ y e
  have erefl : e ≤ e := le_rfl
  by_cases i : x ≤ e <;> by_cases j : y ≤ e <;> simp only [i,j,ite_true,ite_false] <;> grind

omit [BoundedOrder L] in
theorem unLink : Uni e T ↔ unin e T := by
  have h := neutralLink (p:=fun _ : L => True) (e:=e) (T:=T) trivial
  simpa [Uni,combineOn,unin] using h

theorem tableLink (a : middle e) (T : L → L → L) (I : L → L) :
    floorLaw e T (floorCon e T id I) (∀ x, sideways e x → ¬ I x ≤ e) ↔
    ((∀ x, separate e x → ¬ I x ≤ e) → (unin e (fromInside e T I) ↔
      ∀ x y, lo e x → lo e y → ⊥ < T x y)) ∧
    ((∃ x, lo e x) → (unin e (fromInside e T I) ↔
       (∀ x y, lo e x → lo e y → ⊥ < T x y) ∧ ∀ x, separate e x → ¬ I x ≤ e)) := by
  have eq : floorCon e T id I = fromInside e T I := funext fun x => funext (collapse a T x)
  rw [eq,floorLaw,unLink]
  rfl

theorem ground : Audit.A4907.claim_20 ↔ Audit.A4907s20.claim_1.{0} := by
  constructor
  · intro h L _ _ e T I low high t i
    have nt : Neutral (Low e) e T := (neutralLink (p:=(· ≤ e)) le_rfl).mpr t
    have ni : Inside I := ⟨i.1,i.2.1,i.2.2⟩
    exact (tableLink ⟨low,high⟩ T I).mp (h L e ⟨low,high⟩ T nt I ni)
  intro h L _ _ e a T t I i
  exact (tableLink a T I).mpr (h L e T I a.1 a.2
    ((neutralLink (p:=(· ≤ e)) le_rfl).mp t) ⟨i.ext,i.join,i.idem⟩)

universe v w
-- The two versions quantify over different universes. Work on a
-- countably generated sublattice, closed under every operation occurring
-- in either formula, with prescribed test points.
inductive Node49
  | low | high | center | mark (i j : Fin 4)
  | meet (a b : Node49) | join (a b : Node49)
  | op (a b : Node49) | one (a : Node49) | two (a : Node49)
  deriving Countable

variable {K : Type v} [Lattice K] [BoundedOrder K]
  {M : Type w} [Lattice M] [BoundedOrder M]

def evaluate49 (e : K) (t : Fin 4 → Fin 4 → K) (S : K → K → K) (c d : K → K) :
    Node49 → K
  | .low => ⊥
  | .high => ⊤
  | .center => e
  | .mark i j => t i j
  | .meet a b => evaluate49 e t S c d a ⊓ evaluate49 e t S c d b
  | .join a b => evaluate49 e t S c d a ⊔ evaluate49 e t S c d b
  | .op a b => S (evaluate49 e t S c d a) (evaluate49 e t S c d b)
  | .one a => c (evaluate49 e t S c d a)
  | .two a => d (evaluate49 e t S c d a)

structure Copy49 (f : M → K) (S : K → K → K) (c d : K → K)
    (T : M → M → M) (g h : M → M) : Prop where
  inj : Function.Injective f
  le (x y) : f x ≤ f y ↔ x ≤ y
  lt (x y) : f x < f y ↔ x < y
  top : f ⊤ = ⊤
  bot : f ⊥ = ⊥
  meet (x y) : f (x ⊓ y) = f x ⊓ f y
  join (x y) : f (x ⊔ y) = f x ⊔ f y
  op (x y) : f (T x y) = S (f x) (f y)
  one (x) : f (g x) = c (f x)
  two (x) : f (h x) = d (f x)

theorem sample49 (e : K) (S : K → K → K) (c d : K → K) (t : Fin 4 → Fin 4 → K) :
    ∃ (D : Type w) (_ : Lattice D) (_ : BoundedOrder D)
      (f : D → K) (T : D → D → D) (g h : D → D) (a : D),
      Copy49 f S c d T g h ∧ f a = e ∧ ∀ i j, ∃ x, f x = t i j := by
  let V := evaluate49 e t S c d
  let A := Set.range V
  have : Countable A := Set.countable_coe_iff.mpr (Set.countable_range _)
  have : Small.{w} A := Countable.toSmall A
  let D := Shrink.{w} A
  let b : D ≃ A := (equivShrink A).symm
  let f : D → K := fun x => (b x).val
  have inj : Function.Injective f := Subtype.val_injective.comp b.injective
  have rep (x : D) : ∃ z, V z = f x := (b x).property
  choose code he using rep
  let ofNode (u) := b.symm ⟨V u,u,rfl⟩
  have eval (u) : f (ofNode u) = V u := by simp [f,ofNode]
  let : Max D := ⟨fun x y => ofNode (.join (code x) (code y))⟩
  let : Min D := ⟨fun x y => ofNode (.meet (code x) (code y))⟩
  let : LE D := ⟨fun x y => f x ≤ f y⟩
  let : LT D := ⟨fun x y => f x < f y⟩
  have join (x y) : f (x ⊔ y) = f x ⊔ f y := by
    change f (ofNode (.join (code x) (code y))) = _
    rw [eval];exact congrArg₂ (· ⊔ ·) (he _) (he _)
  have meet (x y) : f (x ⊓ y) = f x ⊓ f y := by
    change f (ofNode (.meet (code x) (code y))) = _
    rw [eval];exact congrArg₂ (· ⊓ ·) (he _) (he _)
  let lat : Lattice D := inj.lattice f Iff.rfl Iff.rfl join meet
  let bnd : BoundedOrder D := {
    top := ofNode .high
    bot := ofNode .low
    le_top := fun x => show f x ≤ f (ofNode .high) by rw [eval];exact le_top
    bot_le := fun x => show f (ofNode .low) ≤ f x by rw [eval];exact bot_le }
  refine ⟨D,lat,bnd,f,fun x y => ofNode (.op (code x) (code y)),fun x => ofNode (.one (code x)),
    fun x => ofNode (.two (code x)),ofNode .center,?_,eval .center,
    fun i j => ⟨_,eval (.mark i j)⟩⟩
  refine ⟨inj,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,eval .high,eval .low,meet,join,?_,?_,?_⟩
  · intro x y;rw [eval];exact congrArg₂ S (he _) (he _)
  · intro x;rw [eval];exact congrArg c (he _)
  intro x;rw [eval];exact congrArg d (he _)

variable {f : M → K} {S : K → K → K} {c d : K → K} {U : M → M → M} {g h : M → M}

theorem Copy49.restrict (m : Copy49 f S c d U g h) {a : M} {p : K → Prop} {r : M → Prop}
    (eq : ∀ x, p (f x) ↔ r x) (hs : combineOn p (f a) S) : combineOn r a U := by
  obtain ⟨unit,cl,comm,assoc,mono⟩ := hs
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    apply m.inj
    rw [m.op,unit _ ((eq x).mpr hx)]
  · intro x y hx hy
    rw [← eq,m.op]
    exact cl _ _ ((eq x).mpr hx) ((eq y).mpr hy)
  · intro x y hx hy
    apply m.inj
    rw [m.op,m.op,comm _ _ ((eq x).mpr hx) ((eq y).mpr hy)]
  · intro x y z hx hy hz
    apply m.inj
    simp only [m.op]
    exact assoc _ _ _ ((eq x).mpr hx) ((eq y).mpr hy) ((eq z).mpr hz)
  intro x y z t hx hy hz ht xz yt
  rw [← m.le,m.op,m.op]
  exact mono _ _ _ _ ((eq x).mpr hx) ((eq y).mpr hy) ((eq z).mpr hz) ((eq t).mpr ht)
    ((m.le _ _).mpr xz) ((m.le _ _).mpr yt)

theorem Copy49.botTest (m : Copy49 f S c d U g h) (a : M) : ⊥ < f a ↔ ⊥ < a := by
  rw [← m.bot,m.lt]

theorem Copy49.topTest (m : Copy49 f S c d U g h) (a : M) : f a < ⊤ ↔ a < ⊤ := by
  rw [← m.top,m.lt]

theorem Copy49.sideTest (m : Copy49 f S c d U g h) (a x : M) :
    separate (f a) (f x) ↔ separate a x := by simp only [separate,m.le]
theorem Copy49.inner (m : Copy49 f S c d U g h) (ic : inside c) : inside g := by
  obtain ⟨small,meet,idem⟩ := ic
  refine ⟨fun x => (m.le _ _).mp (by rw [m.one];exact small _),?_,?_⟩
  · intro x y
    apply m.inj
    simp only [m.meet,m.one,meet]
  intro x
  apply m.inj
  rw [m.one,m.one,idem]

theorem Copy49.loTest (m : Copy49 f S c d U g h) (a x : M) :
    lo (f a) (f x) ↔ lo a x := by simp only [lo,m.lt,m.botTest]

theorem Copy49.hiTest (m : Copy49 f S c d U g h) (a x : M) :
    hi (f a) (f x) ↔ hi a x := by simp only [hi,m.lt,m.topTest]

theorem Copy49.preservesOp (m : Copy49 f S c d U g h) (a x y : M) :
    f (fromInside a U g x y) = fromInside (f a) S c (f x) (f y) := by
  have z (v) : f v = ⊥ ↔ v = ⊥ := by rw [← m.bot,m.inj.eq_iff]
  unfold fromInside
  simp only [apply_ite f,m.loTest,m.hiTest,m.botTest,m.sideTest,m.lt,m.le,m.inj.eq_iff,
    m.join,m.meet,m.op,m.one,m.bot,m.top,z]

-- Four universal tests suffice. When a test fails choose a single
-- violating tuple, and include its entries in the generating family.
def exam (e : K) (F : K → K → K) (x y z t : K) :=
  F e x = x ∧ F x y = F y x ∧ F (F x y) z = F x (F y z) ∧
    (x ≤ z → y ≤ t → F x y ≤ F z t)

omit [BoundedOrder K] in
theorem examAll {e : K} {F : K → K → K} : unin e F ↔ ∀ x y z t, exam e F x y z t := by
  constructor
  · rintro ⟨a,b,c,d⟩ x y z t
    exact ⟨a x,b x y,c x y z,d x y z t⟩
  intro r
  exact ⟨fun x => (r x x x x).1,fun x y => (r x y y y).2.1,
    fun x y z => (r x y z z).2.2.1,fun x y z t => (r x y z t).2.2.2⟩

theorem Copy49.examEq (m : Copy49 f S c d U g h) (a x y z t : M) :
    exam (f a) (fromInside (f a) S c) (f x) (f y) (f z) (f t) ↔
    exam a (fromInside a U g) x y z t := by
  simp only [exam,← m.preservesOp,m.inj.eq_iff,m.le]

omit [Lattice K] [BoundedOrder K] in
theorem witness49 (e : K) (P : K → K → K → K → Prop) :
    ∃ t : Fin 4 → K, P (t 0) (t 1) (t 2) (t 3) → ∀ x y z u, P x y z u := by
  by_cases all : ∀ x y z u, P x y z u
  · exact ⟨fun _ => e,fun _ => all⟩
  push Not at all
  obtain ⟨a,b,c,d,h⟩ := all
  exact ⟨![a,b,c,d],fun p => (h p).elim⟩

omit [Lattice K] [BoundedOrder K] [Lattice M] [BoundedOrder M] in
theorem captured49 {t : Fin 4 → K} {P : K → K → K → K → Prop}
    {Q : M → M → M → M → Prop}
    (r : P (t 0) (t 1) (t 2) (t 3) → ∀ x y z u, P x y z u)
    (ht : ∀ i, ∃ x, f x = t i)
    (eq : ∀ x y z u, P (f x) (f y) (f z) (f u) ↔ Q x y z u) :
    (∀ x y z u, P x y z u) ↔ ∀ x y z u, Q x y z u := by
  refine ⟨fun h x y z u => (eq _ _ _ _).mp (h _ _ _ _),fun h => r ?_⟩
  obtain ⟨a,ha⟩ := ht 0
  obtain ⟨b,hb⟩ := ht 1
  obtain ⟨c,hc⟩ := ht 2
  obtain ⟨d,hd⟩ := ht 3
  rw [← ha,← hb,← hc,← hd,eq]
  exact h _ _ _ _

theorem rebase20 (proof : Audit.A4907s20.claim_1.{w}) : Audit.A4907s20.claim_1.{v} := by
  intro K _ _ e S c loE hiE norm op
  obtain ⟨A,ha⟩ := witness49 e (exam e (fromInside e S c))
  obtain ⟨B,hb⟩ := witness49 e (fun x _ _ _ => separate e x → ¬ c x ≤ e)
  obtain ⟨R,hr⟩ := witness49 e (fun x y _ _ => lo e x → lo e y → ⊥ < S x y)
  obtain ⟨D,hd⟩ := witness49 e (fun x _ _ _ => ¬ lo e x)
  obtain ⟨W,l,b,f,T,g,h,a,m,rfl,repr⟩ := sample49.{v,w} e S c c ![A,B,R,D]
  have sn : combineOn (· ≤ a) a T := m.restrict (fun z => m.le z a) norm
  have small := proof W a T g ((m.botTest _).mp loE) ((m.topTest _).mp hiE) sn (m.inner op)
  have eqU : unin (f a) (fromInside (f a) S c) ↔ unin a (fromInside a T g) := by
    rw [examAll,examAll]
    exact captured49 ha (repr 0) (m.examEq a)
  have eqG := captured49 (P:=fun x _ _ _ => separate (f a) x → ¬ c x ≤ f a) (t:=B)
    (Q:=fun x _ _ _ => separate a x → ¬ g x ≤ a) hb (repr 1)
    (fun x _ _ _ => by simp only [m.sideTest,← m.one,m.le])
  have eqP := captured49 (P:=fun x y _ _ => lo (f a) x → lo (f a) y → ⊥ < S x y) (t:=R)
    (Q:=fun x y _ _ => lo a x → lo a y → ⊥ < T x y) hr (repr 2)
    (fun x y _ _ => by simp only [m.loTest,← m.op,m.botTest])
  have eqE := captured49 (P:=fun x _ _ _ => ¬lo (f a) x) (t:=D)
    (Q:=fun x _ _ _ => ¬lo a x) hd (repr 3)
    (fun x _ _ _ => not_congr (m.loTest a x))
  simp only [forall_const] at eqG eqP eqE
  have someLo := not_congr eqE
  push Not at someLo
  dsimp only
  rw [eqG,eqP,eqU,someLo]
  exact small

theorem solution : Audit.A4907.claim_20 ↔ Audit.A4907s20.claim_1.{v} :=
  ground.trans ⟨rebase20,rebase20⟩

end Sub.S8054
