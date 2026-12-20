import Mathlib
import Audit.A4907
import Audit.A4907s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4907s22

-- Revalidation of the structural proof in Sub.S8272 originally submitted by ysuny1172.
open Audit.A4907
open Audit.A4907s22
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

theorem mainTable (h : middle e) (c d : L → L) (x y : L) :
    con e T c d x y = theorem31 e T c d x y := by
  unfold con merge act liftAt theorem31 crossVal separate lo
  have b := h.1
  simp only [lt_iff_le_and_ne,bot_le,true_and]
  have xm := @le_antisymm L _ x e
  have ym := @le_antisymm L _ y e
  have erefl : e ≤ e := le_rfl
  have xp : x = ⊥ → x ≤ e := by rintro rfl;exact bot_le
  have yp : y = ⊥ → y ≤ e := by rintro rfl;exact bot_le
  by_cases i : e ≤ x <;> by_cases j : e ≤ y <;> simp only [i,j,ite_true,ite_false] <;> grind (splits := 15)

-- Only the mixed cells involve either operator. The two tables have the
-- very same expression in those cells. Thus the comparison transfers
-- from one pair of operators to another for fixed S.
theorem changeMaps (c d : L → L) (x y : L)
    (u : theorem31 e T id id x y = table31 e T id id x y) :
    theorem31 e T c d x y = table31 e T c d x y := by
  have non : ¬ ((lo e x ∧ e < y) ∨ (e < x ∧ lo e y) ∨
        (separate e x ∧ e < y) ∨ (e < x ∧ separate e y)) →
      ∀ c d, crossVal e c d x y = ⊥ := by
    intro h c d
    unfold crossVal
    grind
  by_cases act : (lo e x ∧ e < y) ∨ (e < x ∧ lo e y) ∨
        (separate e x ∧ e < y) ∨ (e < x ∧ separate e y)
  · unfold theorem31 table31
    unfold lo separate at *
    simp only [lt_iff_le_and_ne] at act ⊢
    have xm := @le_antisymm L _ x e
    have ym := @le_antisymm L _ y e
    have erefl : e ≤ e := le_rfl
    grind
  simp only [theorem31,table31,non act] at u ⊢
  exact u

theorem defaultValid (a : middle e) (t : Neutral (High e) e T) :
    Uni e (con e T id id) := by
  have eq : liftAt e id id = id := by
    funext x
    simp [liftAt];exact Eq.symm
  unfold con
  rw [eq]
  exact merge_valid a t ⟨rfl,fun h => h,fun _ => le_rfl,fun _ => le_sup_left,
    fun _ _ h => h,fun _ => rfl⟩

theorem panelTable (e : L) (S : Bin L) (c d : L → L) (x y : L) :
    panel e S c d x y = table31 e S c d x y := by
  unfold panel table31 crossVal StrictLo lo sideways separate
  split_ifs <;> rfl

theorem ground : Audit.A4907.claim_22 ↔ Audit.A4907s22.claim_1.{0} := by
  constructor
  · intro h L _ _ e S c d low high t _ _ _ x y
    have a : middle e := ⟨low,high⟩
    have nt : Neutral (High e) e S := (neutralLink (p:=(e ≤ ·)) le_rfl).mpr t
    have eq := h L e a S nt id id closed_id closed_id (fun _ _ => le_rfl) (defaultValid a nt)
    apply changeMaps
    rw [← mainTable a,eq,panelTable]
  intro h L _ _ e a S t c d p q r _
  funext x y
  rw [mainTable a,panelTable]
  exact h L e S c d a.1 a.2 ((neutralLink (p:=(e ≤ ·)) le_rfl).mp t)
    ⟨p.ext,p.join,p.idem⟩ ⟨q.ext,q.join,q.idem⟩ r x y

universe v w
variable {K : Type v} [Lattice K] [BoundedOrder K]
  {M : Type w} [Lattice M] [BoundedOrder M]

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

-- Close a countable set of test points under all operations used in
-- the two tables. The result works for an arbitrary countable family.
def grow (S : K → K → K) (c d : K → K) (A : Set K) :=
  A ∪ (c '' A ∪ d '' A) ∪
    (Set.image2 S A A ∪ Set.image2 (· ⊔ ·) A A ∪ Set.image2 (· ⊓ ·) A A)

omit [BoundedOrder K] in
theorem generated (S : K → K → K) (c d : K → K) (P : Set K) (p : P.Countable) :
    ∃ A : Set K, A.Countable ∧ P ⊆ A ∧ grow S c d A ⊆ A := by
  let W := fun i => (grow S c d)^[i] P
  have step (i : ℕ) : W (i+1) = grow S c d (W i) := Function.iterate_succ_apply' _ _ _
  have mono : Monotone W := monotone_nat_of_le_succ (by
    intro i
    rw [step]
    exact fun x h => Or.inl (Or.inl h))
  have cnt (i) : (W i).Countable := by
    induction i with
    | zero => exact p
    | succ i t =>
      rw [step]
      exact (t.union ((t.image c).union (t.image d))).union
        (((t.image2 t S).union (t.image2 t (· ⊔ ·))).union (t.image2 t (· ⊓ ·)))
  let A := ⋃ i, W i
  refine ⟨A,Set.countable_iUnion cnt,Set.subset_iUnion W 0,?_⟩
  have both (x y : K) (a : x ∈ A) (b : y ∈ A) : ∃ i, x ∈ W i ∧ y ∈ W i := by
    obtain ⟨i,u⟩ := Set.mem_iUnion.mp a
    obtain ⟨j,v⟩ := Set.mem_iUnion.mp b
    exact ⟨max i j,mono (le_max_left _ _) u,mono (le_max_right _ _) v⟩
  have add {x i} (h : x ∈ grow S c d (W i)) : x ∈ A :=
    Set.mem_iUnion.mpr ⟨i+1,by rwa [step]⟩
  rintro x ((h|h|h)|((h|h)|h))
  · exact h
  · obtain ⟨y,t,rfl⟩ := h
    obtain ⟨i,v⟩ := Set.mem_iUnion.mp t
    exact add (Or.inl (Or.inr (Or.inl ⟨y,v,rfl⟩)))
  · obtain ⟨y,t,rfl⟩ := h
    obtain ⟨i,v⟩ := Set.mem_iUnion.mp t
    exact add (Or.inl (Or.inr (Or.inr ⟨y,v,rfl⟩)))
  · obtain ⟨y,a,z,b,rfl⟩ := h
    obtain ⟨i,u,v⟩ := both y z a b
    exact add (Or.inr (Or.inl (Or.inl ⟨y,u,z,v,rfl⟩)))
  · obtain ⟨y,a,z,b,rfl⟩ := h
    obtain ⟨i,u,v⟩ := both y z a b
    exact add (Or.inr (Or.inl (Or.inr ⟨y,u,z,v,rfl⟩)))
  obtain ⟨y,a,z,b,rfl⟩ := h
  obtain ⟨i,u,v⟩ := both y z a b
  exact add (Or.inr (Or.inr ⟨y,u,z,v,rfl⟩))

theorem liftData (e : K) (S : K → K → K) (c d : K → K) (P : Set K) (p : P.Countable) :
    ∃ (D : Type w) (_ : Lattice D) (_ : BoundedOrder D)
      (f : D → K) (T : D → D → D) (g h : D → D) (a : D),
      Copy49 f S c d T g h ∧ f a = e ∧ P ⊆ Set.range f := by
  obtain ⟨A,q,sub,cl⟩ := generated S c d (insert e (insert ⊥ (insert ⊤ P)))
    (((p.insert _).insert _).insert _)
  have : Countable A := Set.countable_coe_iff.mpr q
  have : Small.{w} A := Countable.toSmall A
  let D := Shrink.{w} A
  let ι : D ≃ A := (equivShrink A).symm
  let f := fun x : D => (ι x).val
  have inj : Function.Injective f := Subtype.val_injective.comp ι.injective
  have repr {x} (u : x ∈ A) : ∃ y, f y=x := ⟨ι.symm ⟨x,u⟩,by simp [f]⟩
  have mf (x) : f x ∈ A := (ι x).property
  have join (x y) : ∃ z, f z=f x ⊔ f y :=
    repr (cl (Or.inr (Or.inl (Or.inr ⟨_,mf x,_,mf y,rfl⟩))))
  have meet (x y) : ∃ z, f z=f x ⊓ f y :=
    repr (cl (Or.inr (Or.inr ⟨_,mf x,_,mf y,rfl⟩)))
  choose J eqJ using join
  choose B eqB using meet
  let : Max D := ⟨J⟩
  let : Min D := ⟨B⟩
  let : LE D := ⟨fun x y => f x ≤ f y⟩
  let : LT D := ⟨fun x y => f x < f y⟩
  let lat : Lattice D := inj.lattice f Iff.rfl Iff.rfl eqJ eqB
  obtain ⟨z,z0⟩ := repr (sub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  obtain ⟨t,t1⟩ := repr (sub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  let bnd : BoundedOrder D := {
    top := t, bot := z
    le_top := fun x => show f x ≤ f t by rw [t1];exact le_top
    bot_le := fun x => show f z ≤ f x by rw [z0];exact bot_le }
  have op (x y) : ∃ z, f z=S (f x) (f y) :=
    repr (cl (Or.inr (Or.inl (Or.inl ⟨_,mf x,_,mf y,rfl⟩))))
  have one (x) : ∃ z, f z=c (f x) := repr (cl (Or.inl (Or.inr (Or.inl ⟨_,mf x,rfl⟩))))
  have two (x) : ∃ z, f z=d (f x) := repr (cl (Or.inl (Or.inr (Or.inr ⟨_,mf x,rfl⟩))))
  choose T ht using op
  choose g hg using one
  choose h hh using two
  obtain ⟨a,eq⟩ := repr (sub (Set.mem_insert _ _))
  exact ⟨D,lat,bnd,f,T,g,h,a,⟨inj,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    t1,z0,eqB,eqJ,ht,hg,hh⟩,eq,fun _ u => repr (sub (Or.inr (Or.inr (Or.inr u))))⟩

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

theorem closeMap (m : Copy49 f S c d U g h) {C : K → K} {G : M → M}
    (rel : ∀ x, f (G x) = C (f x)) (ic : exterior C) : exterior G := by
  obtain ⟨ext,join,idem⟩ := ic
  refine ⟨fun x => (m.le _ _).mp (by rw [rel];exact ext _),?_,?_⟩
  · intro x y
    apply m.inj
    simp only [m.join,rel,join]
  intro x
  apply m.inj
  rw [rel,rel,idem]

theorem Copy49.cross (m : Copy49 f S c d U g h) (a x y : M) :
    f (crossVal a g h x y) = crossVal (f a) c d (f x) (f y) := by
  unfold crossVal lo
  simp only [apply_ite f,m.botTest,m.sideTest,m.lt,m.join,m.meet,m.one,m.two,m.bot]

theorem Copy49.formA (m : Copy49 f S c d U g h) (a x y : M) :
    f (theorem31 a U g h x y) = theorem31 (f a) S c d (f x) (f y) := by
  unfold theorem31 lo
  simp only [apply_ite f,m.botTest,m.sideTest,m.lt,m.le,m.inj.eq_iff,m.op,m.cross]

theorem Copy49.formB (m : Copy49 f S c d U g h) (a x y : M) :
    f (table31 a U g h x y) = table31 (f a) S c d (f x) (f y) := by
  have z (v) : f v = ⊥ ↔ v = ⊥ := by rw [← m.bot,m.inj.eq_iff]
  unfold table31
  simp only [apply_ite f,m.lt,m.inj.eq_iff,ne_eq,z,m.op,m.cross]

theorem rebase22 (proof : Audit.A4907s22.claim_1.{w}) : Audit.A4907s22.claim_1.{v} := by
  intro K _ _ e S c d loE hiE norm pc pd comp x y
  obtain ⟨D,l,b,f,T,g,h,a,m,rfl,all⟩ := liftData.{v,w} e S c d {x,y} (by simp)
  obtain ⟨u,hx⟩ := all (show x ∈ ({x,y} : Set K) by simp)
  obtain ⟨v,hy⟩ := all (show y ∈ ({x,y} : Set K) by simp)
  subst x y
  have sn : combineOn (a ≤ ·) a T := m.restrict (fun z => m.le a z) norm
  have ord (x) (hx : ¬a ≤ x) : g x ≤ h x := by
    rw [← m.le,m.one,m.two]
    exact comp _ (mt (m.le _ _).mp hx)
  have small := proof D a T g h ((m.botTest _).mp loE) ((m.topTest _).mp hiE) sn
    (closeMap m m.one pc) (closeMap m m.two pd) ord u v
  rw [← m.formA,← m.formB,small]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4907.claim_22 ↔ Audit.A4907s22.claim_1.{v} :=
  ground.trans ⟨rebase22,rebase22⟩

end Sub.S4907s22
