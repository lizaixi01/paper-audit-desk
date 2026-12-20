import Mathlib
import Audit.A4907
import Audit.A4907s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4907s41

-- Revalidation of the structural proof in Sub.S8273 originally submitted by ysuny1172.
open Audit.A4907
open Audit.A4907s41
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
    floorCon e T id I x y = specialized e T I x y := by
  change (if x = ⊥ ∨ y = ⊥ then ⊥
    else if x ≤ e then
      (if y ≤ e then T x y else if x = e then y else
        if y = ⊤ then ⊤ else (if e ≤ y then y else I y) ⊔ (y ⊓ e))
    else if y ≤ e then (if y = e then x else
        if x = ⊤ then ⊤ else (if e ≤ x then x else I x) ⊔ (x ⊓ e))
    else ⊤) = _
  unfold specialized hi lo separate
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

theorem dualTable (e : L) (T : L → L → L) (I : L → L) (x y : L) :
    printed38 (L:=Lᵒᵈ) e T I x y = printedDual e T I x y := by
  have l (v : L) : StrictHi (L:=Lᵒᵈ) e v ↔ lo e v := and_comm
  have r (v : L) : StrictLo (L:=Lᵒᵈ) e v ↔ hi e v := and_comm
  have s (v : L) : sideways (Z:=Lᵒᵈ) e v ↔ separate e v := and_comm
  unfold printed38 printedDual
  simp only [l,r,s]
  simp only [@and_comm (⊥ < x) (x ≤ e),@and_comm (⊥ < y) (y ≤ e)]
  rfl

theorem ground : Audit.A4907.claim_41 ↔ Audit.A4907s41.claim_1.{0} := by
  constructor
  · intro h L _ _ e T I low high t i x y
    have lower : Neutral (Low e) e T := (neutralLink (p:=(· ≤ e)) le_rfl).mpr t
    have nt : Neutral (X:=Lᵒᵈ) (High (L:=Lᵒᵈ) e) e T := lower.flip
    have c : Closing (L:=Lᵒᵈ) I := ⟨i.1,i.2.1,i.2.2⟩
    have eq := congrFun (congrFun (h Lᵒᵈ e ⟨high,low⟩ T nt I c) x) y
    rw [← dualTable,← collapse ⟨low,high⟩]
    exact eq.symm
  intro h L _ _ e he S t d c
  have a : middle (L:=Lᵒᵈ) e := ⟨he.2,he.1⟩
  have st := (neutralLink (L:=Lᵒᵈ) (e:=e) (p:=fun x => x ≤ OrderDual.toDual e) le_rfl).mp t.flip
  funext x y
  have eq := h Lᵒᵈ e S d he.2 he.1 st ⟨c.ext,c.join,c.idem⟩ x y
  exact (dualTable (L:=Lᵒᵈ) e S d x y).trans (eq.symm.trans (collapse (L:=Lᵒᵈ) (I:=d) a S x y).symm)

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
    f (specialized a U g x y) = specialized (f a) S c (f x) (f y) := by
  have z (v) : f v = ⊥ ↔ v = ⊥ := by rw [← m.bot,m.inj.eq_iff]
  unfold specialized
  simp only [apply_ite f,m.loTest,m.hiTest,m.botTest,m.sideTest,m.lt,m.le,m.inj.eq_iff,
    m.join,m.meet,m.op,m.one,m.bot,m.top,z]

theorem Copy49.preservesPrinted (m : Copy49 f S c d U g h) (a x y : M) :
    f (printedDual a U g x y) = printedDual (f a) S c (f x) (f y) := by
  have z (v) : f v = ⊥ ↔ v = ⊥ := by rw [← m.bot,m.inj.eq_iff]
  unfold printedDual
  simp only [apply_ite f,m.loTest,m.hiTest,m.botTest,m.sideTest,m.lt,m.le,m.inj.eq_iff,
    m.join,m.meet,m.op,m.one,m.bot,m.top,z]

theorem rebase41 (proof : Audit.A4907s41.claim_1.{w}) : Audit.A4907s41.claim_1.{v} := by
  intro K _ _ e S c loE hiE norm op x y
  obtain ⟨D,l,b,f,T,g,h,a,m,rfl,all⟩ := liftData.{v,w} e S c c {x,y} (by simp)
  obtain ⟨u,hx⟩ := all (show x ∈ ({x,y} : Set K) by simp)
  obtain ⟨v,hy⟩ := all (show y ∈ ({x,y} : Set K) by simp)
  subst x y
  have sn : combineOn (· ≤ a) a T := m.restrict (fun z => m.le z a) norm
  have small := proof D a T g ((m.botTest _).mp loE) ((m.topTest _).mp hiE) sn (m.inner op) u v
  rw [← m.preservesOp,← m.preservesPrinted,small]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4907.claim_41 ↔ Audit.A4907s41.claim_1.{v} :=
  ground.trans ⟨rebase41,rebase41⟩

end Sub.S4907s41
