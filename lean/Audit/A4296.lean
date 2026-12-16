import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4296

open scoped Classical

variable {L : Type} [Lattice L] [BoundedOrder L]

def off (e x : L) : Prop := ¬ x ≤ e ∧ ¬ e ≤ x
def inside (e : L) : Prop := ⊥ < e ∧ e < ⊤

structure OnPart (D : L → Prop) (e : L) (F : L → L → L) : Prop where
  closed : ∀ {x y}, D x → D y → D (F x y)
  comm : ∀ {x y}, D x → D y → F x y = F y x
  assoc : ∀ {x y z}, D x → D y → D z → F (F x y) z = F x (F y z)
  mono : ∀ {x y z}, D x → D y → D z → x ≤ y → F x z ≤ F y z
  unit : ∀ {x}, D x → F e x = x

def Lower (e : L) := OnPart (fun x => x ≤ e) e
def Upper (e : L) := OnPart (fun x => e ≤ x) e

structure Uni (e : L) (F : L → L → L) : Prop where
  comm : ∀ x y, F x y = F y x
  assoc : ∀ x y z, F (F x y) z = F x (F y z)
  mono : ∀ x y z, x ≤ y → F x z ≤ F y z
  monoR : ∀ x y z, x ≤ y → F z x ≤ F z y
  unit : ∀ x, F e x = x

noncomputable def extendUp (e : L) (S M : L → L → L) (x y : L) : L :=
  if e ≤ x then if e ≤ y then S x y else y
  else if e ≤ y then x else M x y

structure Below (e : L) (M : L → L → L) : Prop where
  bound : ∀ {x y}, ¬ e ≤ x → ¬ e ≤ y → M x y ≤ x ⊓ y
  comm : ∀ {x y}, ¬ e ≤ x → ¬ e ≤ y → M x y = M y x
  assoc : ∀ {x y z}, ¬ e ≤ x → ¬ e ≤ y → ¬ e ≤ z → M (M x y) z = M x (M y z)
  mono : ∀ {x y z}, ¬ e ≤ x → ¬ e ≤ y → ¬ e ≤ z → x ≤ y → M x z ≤ M y z

variable {e x y z : L} {T S M : L → L → L}

omit [BoundedOrder L] in
theorem Below.closed (h : Below e M) (hx : ¬ e ≤ x) (hy : ¬ e ≤ y) :
    ¬ e ≤ M x y := fun a => hx (a.trans ((h.bound hx hy).trans inf_le_left))

omit [BoundedOrder L] in
theorem joined (hs : Upper e S) (hm : Below e M) : Uni e (extendUp e S M) := by
  have c : ∀ x y, extendUp e S M x y = extendUp e S M y x := by
    intro x y
    by_cases hx : e ≤ x <;> by_cases hy : e ≤ y <;> simp only [extendUp,hx,hy,ite_true,ite_false]
    · exact hs.comm hx hy
    · exact hm.comm hx hy
  have m : ∀ x y z, x ≤ y → extendUp e S M x z ≤ extendUp e S M y z := by
    intro x y z h
    by_cases hx : e ≤ x
    · have hy := hx.trans h
      by_cases hz : e ≤ z
      · simpa only [extendUp,hx,hy,hz,ite_true] using hs.mono hx hy hz h
      · simp [extendUp,hx,hy,hz]
    by_cases hz : e ≤ z
    · by_cases hy : e ≤ y
      · simp only [extendUp,hx,hy,hz,ite_false,ite_true]
        exact h.trans ((hs.unit hy).symm.trans_le
          ((hs.mono le_rfl hz hy hz).trans_eq (hs.comm hz hy)))
      · simpa [extendUp,hx,hy,hz] using h
    by_cases hy : e ≤ y
    · simpa only [extendUp,hx,hy,hz,ite_false,ite_true] using
        (hm.bound hx hz).trans (inf_le_right : x ⊓ z ≤ z)
    · simpa only [extendUp,hx,hy,hz,ite_false] using hm.mono hx hy hz h
  refine ⟨c,?_,m,fun x y z h => by rw [c z x,c z y]; exact m _ _ _ h,?_⟩
  · intro x y z
    by_cases hx : e ≤ x <;> by_cases hy : e ≤ y <;> by_cases hz : e ≤ z <;>
      simp only [extendUp,hx,hy,hz,ite_false,ite_true]
    · simp only [hs.closed hx hy,hs.closed hy hz,ite_true,hs.assoc hx hy hz]
    · simp only [hs.closed hx hy,ite_true]
    · simp only [hm.closed hy hz,ite_false]
    · simp only [hs.closed hy hz,ite_true]
    · simp only [hm.closed hx hy,ite_false]
    · simp only [hm.closed hx hy,hm.closed hy hz,ite_false,hm.assoc hx hy hz]
  · intro x
    by_cases hx : e ≤ x
    · simpa [extendUp,hx] using hs.unit hx
    · simp [extendUp,hx]

def stable (e : L) : Prop :=
  ∀ x y, off e x → off e y → off e (x ⊓ y) ∨ x ⊓ y = ⊥

def lowZero (e : L) (T : L → L → L) : Prop :=
  ∀ x y z, x < e → y < e → off e z → x ≤ z → T x y = ⊥

noncomputable def fullMeet (e x y : L) : L :=
  if x ≤ e ∧ y ≤ e then ⊥ else x ⊓ y

noncomputable def splitMeet (e : L) (T : L → L → L) (x y : L) : L :=
  if x ≤ e then if y ≤ e then T x y else ⊥
  else if y ≤ e then ⊥ else x ⊓ y

omit [BoundedOrder L] in
theorem lowInf (hx : x ≤ e) : x ⊓ y ≤ e := inf_le_left.trans hx
omit [BoundedOrder L] in
theorem infLow (hy : y ≤ e) : x ⊓ y ≤ e := inf_le_right.trans hy
omit [BoundedOrder L] in
theorem turn (hx : ¬ e ≤ x) (hl : x ≤ e) : x < e := lt_of_le_not_ge hl hx

theorem fullTriple (h : stable e) (hx : ¬ e ≤ x) (hy : ¬ e ≤ y) (z : L) :
    fullMeet e (fullMeet e x y) z =
      if (x ≤ e ∧ y ≤ e) ∨ (x ≤ e ∨ y ≤ e) ∧ z ≤ e then ⊥ else x ⊓ y ⊓ z := by
  by_cases a : x ≤ e
  · by_cases b : y ≤ e
    · simp [fullMeet,a,b]
    · simp [fullMeet,a,b,lowInf (y := y) a]
  by_cases b : y ≤ e
  · simp [fullMeet,a,b,infLow (x := x) b]
  rcases h x y ⟨a,hx⟩ ⟨b,hy⟩ with d | d
  · simp [fullMeet,a,b,d.1]
  · simp [fullMeet,a,b,d]

theorem fullRules (h : stable e) : Below e (fullMeet e) := by
  have c (x y : L) : fullMeet e x y = fullMeet e y x := by
    simp only [fullMeet,and_comm (a := x ≤ e),inf_comm x y]
  refine ⟨?_,fun {x y} _ _ => c x y,?_,?_⟩
  · intro x y _ _
    unfold fullMeet
    split
    · exact bot_le
    · exact le_rfl
  · intro x y z hx hy hz
    rw [c x (fullMeet e y z), fullTriple h hx hy, fullTriple h hy hz,
        inf_assoc,inf_comm (y ⊓ z) x]
    split_ifs <;> first | rfl | tauto
  · intro x y z _ _ _ hxy
    unfold fullMeet
    split_ifs with a b b
    · exact le_rfl
    · exact bot_le
    · exact (a ⟨hxy.trans b.1,b.2⟩).elim
    · exact inf_le_inf_right z hxy

omit [BoundedOrder L] in
theorem tBound (ht : Lower e T) (hx : x ≤ e) (hy : y ≤ e) : T x y ≤ x ⊓ y := by
  have aux {u v : L} (hu : u ≤ e) (hv : v ≤ e) : T u v ≤ v :=
    (ht.mono hu le_rfl hv hu).trans_eq (ht.unit hv)
  exact le_inf ((ht.comm hx hy).trans_le (aux hy hx)) (aux hx hy)

theorem splitRules (ht : Lower e T) (h : stable e) (ha : lowZero e T) :
    Below e (splitMeet e T) := by
  have t0 {u : L} (hu : u ≤ e) : T ⊥ u = ⊥ :=
    le_bot_iff.mp ((tBound ht bot_le hu).trans inf_le_left)
  have tz {u : L} (hu : u ≤ e) : T u ⊥ = ⊥ := (ht.comm hu bot_le).trans (t0 hu)
  have c (x y : L) : splitMeet e T x y = splitMeet e T y x := by
    by_cases a : x ≤ e <;> by_cases b : y ≤ e <;>
      simp only [splitMeet,a,b,ite_false,ite_true]
    · exact ht.comm a b
    · exact inf_comm _ _
  have inter {x y z : L} (a : off e x) (b : off e y) (d : ¬ z ≤ e) :
      splitMeet e T (x ⊓ y) z = x ⊓ y ⊓ z := by
    rcases h x y a b with g | g
    · simp [splitMeet,g.1,d]
    · simp [splitMeet,g,d]
  have endLow {x y z : L} (a : off e x) (b : off e y) (d : z ≤ e) :
      splitMeet e T (x ⊓ y) z = ⊥ := by
    rcases h x y a b with g | g
    · simp [splitMeet,g.1,d]
    · simp [splitMeet,g,d,t0 d]
  refine ⟨?_,fun {x y} _ _ => c x y,?_,?_⟩
  · intro x y _ _
    by_cases a : x ≤ e <;> by_cases b : y ≤ e <;> simp [splitMeet,a,b]
    exact le_inf_iff.mp (tBound ht a b)
  · intro x y z hx hy hz
    by_cases a : x ≤ e <;> by_cases b : y ≤ e <;> by_cases d : z ≤ e
    · simp only [splitMeet,a,b,d,ite_true,ht.closed a b,ht.closed b d,ht.assoc a b d]
    · simp [splitMeet,a,b,d,ht.closed a b,tz a]
    · simp [splitMeet,a,b,d,t0 d,tz a]
    · rw [show splitMeet e T y z = y ⊓ z by simp [splitMeet,b,d],
          c x (y ⊓ z),endLow ⟨b,hy⟩ ⟨d,hz⟩ a]
      simp [splitMeet,a,b,d]
    · simp [splitMeet,a,b,d,ht.closed b d,t0 d]
    · simp [splitMeet,a,b,d]
    · rw [show splitMeet e T x y = x ⊓ y by simp [splitMeet,a,b],
          endLow ⟨a,hx⟩ ⟨b,hy⟩ d]
      simp [splitMeet,a,b,d]
    · rw [show splitMeet e T x y = x ⊓ y by simp [splitMeet,a,b],
          show splitMeet e T y z = y ⊓ z by simp [splitMeet,b,d],
          inter ⟨a,hx⟩ ⟨b,hy⟩ d,c x (y ⊓ z),inter ⟨b,hy⟩ ⟨d,hz⟩ a,
          inf_assoc,inf_comm (y ⊓ z) x]
  · intro x y z hx hy hz hxy
    by_cases b : y ≤ e
    · have a := hxy.trans b
      by_cases d : z ≤ e
      · simpa only [splitMeet,a,b,d,ite_true] using ht.mono a b d hxy
      · simp [splitMeet,a,b,d]
    by_cases a : x ≤ e
    · by_cases d : z ≤ e
      · simp [splitMeet,a,b,d,ha x z y (turn hx a) (turn hz d) ⟨b,hy⟩ hxy]
      · simp [splitMeet,a,b,d]
    by_cases d : z ≤ e
    · simp [splitMeet,a,b,d]
    · simpa only [splitMeet,a,b,d,ite_false] using inf_le_inf_right z hxy

noncomputable def topSide (e : L) (S : L → L → L) := extendUp e S (fullMeet e)
noncomputable def mixed (e : L) (T S : L → L → L) := extendUp e S (splitMeet e T)
noncomputable def drastic (e x y : L) := if x = e then y else if y = e then x else ⊥
noncomputable def smallSide (e : L) (S : L → L → L) := mixed e (drastic e) S

theorem pullFull (h : Uni e (topSide e S)) : stable e := by
  intro x y hx hy
  have hn : ¬ e ≤ x ⊓ y := fun u => hx.2 (u.trans inf_le_left)
  by_cases b : x ⊓ y ≤ e
  · right
    have t := h.assoc (x ⊓ y) x y
    simpa [topSide,extendUp,fullMeet,hx.1,hx.2,hy.1,hy.2,hn,b,
        inf_eq_left.mpr (inf_le_left : x ⊓ y ≤ x),
        inf_eq_left.mpr (inf_le_right : x ⊓ y ≤ y)] using t
  · exact Or.inl ⟨b,hn⟩

theorem pullSplit (h : Uni e (mixed e T S)) : stable e := by
  intro x y hx hy
  have hn : ¬ e ≤ x ⊓ y := fun u => hx.2 (u.trans inf_le_left)
  by_cases b : x ⊓ y ≤ e
  · right
    have t := h.assoc x x y
    simpa [mixed,extendUp,splitMeet,hx.1,hx.2,hy.1,hy.2,hn,b] using t
  · exact Or.inl ⟨b,hn⟩

theorem pullZero (h : Uni e (mixed e T S)) : lowZero e T := by
  intro x y z hx hy hz le
  simpa [mixed,extendUp,splitMeet,hx.le,hx.not_ge,hy.le,hy.not_ge,hz.1,hz.2]
    using h.mono x z y le

theorem splitIff (ht : Lower e T) (hs : Upper e S) :
    Uni e (mixed e T S) ↔ lowZero e T ∧ stable e :=
  ⟨fun h => ⟨pullZero h,pullSplit h⟩,fun h => joined hs (splitRules ht h.2 h.1)⟩

theorem fullIff (hs : Upper e S) : Uni e (topSide e S) ↔ stable e :=
  ⟨pullFull,fun h => joined hs (fullRules h)⟩

theorem smallIff (hs : Upper e S) : Uni e (smallSide e S) ↔ stable e := by
  have ht : Lower e (drastic e) := by
    constructor
    · intro x y hx hy
      unfold drastic
      split_ifs <;> first | assumption | exact bot_le
    · intro x y _ _
      unfold drastic
      split_ifs <;> simp_all only
    · intro x y z hx hy hz
      by_cases a : x = e
      · simp [drastic,a]
      by_cases b : y = e
      · simp [drastic,a,b]
      by_cases d : z = e
      · simp [drastic,a,b,d]; exact Eq.symm
      have n : (⊥ : L) ≠ e := fun q => a (le_antisymm hx (q ▸ bot_le))
      simp [drastic,a,b,d,n]
    · intro x y z hx hy hz le
      by_cases a : x = e
      · have b := le_antisymm hy (a ▸ le)
        rw [a,b]
      by_cases b : z = e
      · by_cases c : y = e <;> simp [drastic,a,b,c,le,hx]
      simp [drastic,a,b]
    · intro x _
      simp [drastic]
  exact ⟨pullSplit,fun h => (splitIff ht hs).mpr ⟨by
    intro x y z hx hy _ _
    simp [drastic,hx.ne,hy.ne],h⟩⟩

def four (A B C D : Prop) := (A ↔ B) ∧ (B ↔ C) ∧ (C ↔ D)

def meetTest (e : L) (U : L → L → L) : Prop :=
  four (Uni e U)
    ((∀ x, ¬ off e x) ∨ stable e)
    (Set.image2 (· ⊓ ·) {x | off e x} {x | off e x} ⊆ {x | off e x ∨ x = ⊥})
    (OnPart (fun x => off e x ∨ x = ⊥ ∨ x = ⊤) ⊤ (· ⊓ ·))

theorem meetFour {U : L → L → L} (h : Uni e U ↔ stable e) :
    meetTest e U := by
  have b : ((∀ x, ¬ off e x) ∨ stable e) ↔ stable e :=
    ⟨fun t => t.elim (fun f x _ hx _ => (f x hx).elim) id,Or.inr⟩
  have c : (Set.image2 (· ⊓ ·) {x | off e x} {x | off e x} ⊆ {x | off e x ∨ x = ⊥}) ↔
      stable e := by
    constructor
    · intro h x y hx hy
      exact h ⟨x,hx,y,hy,rfl⟩
    · rintro h _ ⟨x,hx,y,hy,rfl⟩
      exact h x y hx hy
  refine ⟨h.trans b.symm,b.trans c.symm,c.trans ⟨?_,?_⟩⟩
  · intro a
    refine ⟨?_,fun _ _ => inf_comm ..,fun _ _ _ => inf_assoc ..,
      fun _ _ _ t => inf_le_inf_right _ t,fun _ => top_inf_eq _⟩
    intro x y hx hy
    rcases hx with hx|rfl|rfl
    · rcases hy with hy|rfl|rfl
      · exact (a x y hx hy).imp_right Or.inl
      · simp
      · simpa using Or.inl (b := x = ⊥ ∨ x = ⊤) hx
    · simp
    · simpa using hy
  · intro t x y hx hy
    rcases t.closed (Or.inl hx) (Or.inl hy) with g|g|g
    · exact Or.inl g
    · exact Or.inr g
    · exact (hx.2 (le_top.trans (g.ge.trans inf_le_left))).elim

open OrderDual

def dualOp (T : L → L → L) : Lᵒᵈ → Lᵒᵈ → Lᵒᵈ :=
  fun x y => toDual (T (ofDual x) (ofDual y))

omit [BoundedOrder L] in
theorem dualUpper (t : Lower e T) : Upper (toDual e) (dualOp T) :=
  ⟨fun a b => t.closed a b, fun a b => congrArg toDual (t.comm a b),
   fun a b c => congrArg toDual (t.assoc a b c),
   fun a b c l => t.mono b a c l,fun a => congrArg toDual (t.unit a)⟩

noncomputable def bigJoin (e : L) (T : L → L → L) (x y : L) : L :=
  ofDual (topSide (toDual e) (dualOp T) (toDual x) (toDual y))

noncomputable def smallJoin (e : L) (T : L → L → L) (x y : L) : L :=
  ofDual (smallSide (toDual e) (dualOp T) (toDual x) (toDual y))

def joinTest (e : L) (U : L → L → L) : Prop :=
  four (Uni e U)
    ((∀ x, ¬ off e x) ∨
      ∀ x y, off e x → off e y → off e (x ⊔ y) ∨ x ⊔ y = ⊤)
    (Set.image2 (· ⊔ ·) {x | off e x} {x | off e x} ⊆ {x | off e x ∨ x = ⊤})
    (OnPart (fun x => off e x ∨ x = ⊥ ∨ x = ⊤) ⊥ (· ⊔ ·))

omit [BoundedOrder L] in
theorem flipUni {F : Lᵒᵈ → Lᵒᵈ → Lᵒᵈ} :
    Uni e (fun x y => ofDual (F (toDual x) (toDual y))) ↔ Uni (toDual e) F := by
  constructor
  · intro t
    exact ⟨fun x y => t.comm (ofDual x) (ofDual y),
      fun x y z => t.assoc (ofDual x) (ofDual y) (ofDual z),
      fun x y z h => t.mono (ofDual y) (ofDual x) (ofDual z) h,
      fun x y z h => t.monoR (ofDual y) (ofDual x) (ofDual z) h,fun x => t.unit (ofDual x)⟩
  · intro t
    exact ⟨fun x y => t.comm (toDual x) (toDual y),
      fun x y z => t.assoc (toDual x) (toDual y) (toDual z),
      fun x y z h => t.mono (toDual y) (toDual x) (toDual z) h,
      fun x y z h => t.monoR (toDual y) (toDual x) (toDual z) h,fun x => t.unit (toDual x)⟩

theorem joinFour {U : L → L → L} (h : Uni e U ↔ stable (toDual e)) :
    joinTest e U := by
  let P := ∀ x y, off e x → off e y → off e (x ⊔ y) ∨ x ⊔ y = ⊤
  have u : stable (toDual e) ↔ P := by
    constructor
    · intro t x y a b
      exact (t (toDual x) (toDual y) a.symm b.symm).imp_left And.symm
    · intro t x y a b
      exact (t (ofDual x) (ofDual y) a.symm b.symm).imp_left And.symm
  have b : ((∀ x, ¬ off e x) ∨ P) ↔ P :=
    ⟨fun t => t.elim (fun f x _ hx _ => (f x hx).elim) id,Or.inr⟩
  have c : (Set.image2 (· ⊔ ·) {x | off e x} {x | off e x} ⊆ {x | off e x ∨ x = ⊤}) ↔ P := by
    constructor
    · intro h x y hx hy
      exact h ⟨x,hx,y,hy,rfl⟩
    · rintro h _ ⟨x,hx,y,hy,rfl⟩
      exact h x y hx hy
  refine ⟨(h.trans u).trans b.symm,b.trans c.symm,c.trans ⟨?_,?_⟩⟩
  · intro a
    refine ⟨?_,fun _ _ => sup_comm ..,fun _ _ _ => sup_assoc ..,
      fun _ _ _ t => sup_le_sup t le_rfl,fun _ => bot_sup_eq _⟩
    intro x y hx hy
    rcases hx with hx|rfl|rfl
    · rcases hy with hy|rfl|rfl
      · exact (a x y hx hy).imp_right Or.inr
      · simpa using Or.inl (b := x = ⊥ ∨ x = ⊤) hx
      · simp
    · simpa using hy
    · simp
  · intro t x y hx hy
    rcases t.closed (Or.inl hx) (Or.inl hy) with g|g|g
    · exact Or.inl g
    · exact (hx.1 (le_sup_left.trans (g.le.trans bot_le))).elim
    · exact Or.inr g

omit [BoundedOrder L] in
theorem parts (e x : L) : x < e ∨ x = e ∨ e < x ∨ off e x := by
  by_cases a : x ≤ e
  · exact (lt_or_eq_of_le a).imp_right Or.inl
  by_cases b : e ≤ x
  · exact Or.inr (Or.inr (Or.inl (lt_of_le_not_ge b a)))
  exact Or.inr (Or.inr (Or.inr ⟨a,b⟩))

noncomputable def fromT (e : L) (T : L → L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y else
  if e < x ∧ e < y then ⊤ else
  if x ≤ e ∧ off e y then y else
  if off e x ∧ y ≤ e then x else x ⊔ y

noncomputable def fromS (e : L) (S : L → L → L) (x y : L) : L :=
  if x < e ∧ y < e then ⊥ else
  if e ≤ x ∧ e ≤ y then S x y else
  if e ≤ x ∧ off e y then y else
  if off e x ∧ e ≤ y then x else x ⊓ y

noncomputable def fromLittleT (e : L) (T : L → L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y else
  if x ≤ e ∧ e < y ∨ e < x ∧ y ≤ e ∨ off e x ∧ off e y then x ⊔ y else
  if x ≤ e ∧ off e y then y else
  if off e x ∧ y ≤ e then x else ⊤

noncomputable def fromLittleS (e : L) (S : L → L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y else
  if x < e ∧ e ≤ y ∨ e ≤ x ∧ y < e ∨ off e x ∧ off e y then x ⊓ y else
  if e ≤ x ∧ off e y then y else
  if off e x ∧ e ≤ y then x else ⊥

noncomputable def fromPair (e : L) (T S : L → L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y else
  if e ≤ x ∧ e ≤ y then S x y else
  if e ≤ x ∧ off e y then y else
  if off e x ∧ e ≤ y then x else
  if x < e ∧ off e y ∨ off e x ∧ y < e then ⊥ else x ⊓ y

theorem tTable (e : L) (T : L → L → L) :
    fromT e T = bigJoin e T ∧ fromLittleT e T = smallJoin e T := by
  suffices h : ∀ x y, fromT e T x y = bigJoin e T x y ∧
      fromLittleT e T x y = smallJoin e T x y from
    ⟨funext fun x => funext fun y => (h x y).1,funext fun x => funext fun y => (h x y).2⟩
  intro x y
  have desc : bigJoin e T x y =
      (if x ≤ e then if y ≤ e then T x y else y
       else if y ≤ e then x else if e ≤ x ∧ e ≤ y then ⊤ else x ⊔ y) := by
    unfold bigJoin topSide extendUp fullMeet
    simp only [toDual_le_toDual,dualOp]
    split_ifs <;> rfl
  have desc' : smallJoin e T x y =
      (if x ≤ e then if y ≤ e then T x y else y
       else if y ≤ e then x else if e ≤ x then
        (if e ≤ y then (if x = e then y else if y = e then x else ⊤) else ⊤)
       else if e ≤ y then ⊤ else x ⊔ y) := by
    unfold smallJoin smallSide mixed extendUp splitMeet drastic
    simp only [toDual_le_toDual,dualOp,toDual_inj]
    split_ifs <;> rfl
  rw [desc,desc']
  rcases parts e x with a|ax|a|a <;> rcases parts e y with b|byy|b|b <;>
    simp_all [fromT,fromLittleT,off,lt_iff_le_not_ge,sup_eq_left,sup_eq_right]
  · exact a.1.trans b.1
  · exact b.1.trans a.1
  · rw [ite_eq_right (lt_of_le_not_ge a.1 a.2).ne',ite_eq_right (lt_of_le_not_ge b.1 b.2).ne']

theorem sTable (e : L) (S : L → L → L) :
    fromS e S = topSide e S ∧ fromLittleS e S = smallSide e S := by
  constructor <;> funext x y <;>
    rcases parts e x with a|ax|a|a <;> rcases parts e y with b|byy|b|b <;>
    simp_all [fromS,fromLittleS,topSide,smallSide,mixed,extendUp,fullMeet,splitMeet,
      drastic,off,lt_iff_le_not_ge,inf_eq_left,inf_eq_right]
  · exact a.1.trans b.1
  · exact b.1.trans a.1
  · rw [ite_eq_right (lt_of_le_not_ge a.1 a.2).ne,ite_eq_right (lt_of_le_not_ge b.1 b.2).ne]
  · exact a.1.trans b.1
  · exact b.1.trans a.1

theorem pairTable (ht : Lower e T) (hs : Upper e S) : fromPair e T S = mixed e T S := by
  funext x y
  rcases parts e x with a|ax|a|a <;> rcases parts e y with b|byy|b|b <;>
    simp_all [fromPair,mixed,extendUp,splitMeet,off,lt_iff_le_not_ge,inf_eq_left,inf_eq_right,
      ht.unit,hs.unit]
  · exact (ht.comm a.1 le_rfl).trans (ht.unit a.1)
  · exact a.1.trans b.1
  · exact b.1.trans a.1

def claim_5 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (S : X → X → X),
  inside e → Upper e S → meetTest e (fromS e S)

def claim_6 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (T : X → X → X),
  inside e → Lower e T → joinTest e (fromLittleT e T)

def claim_7 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (S : X → X → X),
  inside e → Upper e S → meetTest e (fromLittleS e S)

def claim_8 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (T : X → X → X),
  inside e → Lower e T → joinTest e (fromT e T)

theorem prove_claim_5 : claim_5 := by
  intro X _ _ e S _ hs
  rw [(sTable e S).1]
  exact meetFour (fullIff hs)

theorem prove_claim_6 : claim_6 := by
  intro X _ _ e T _ ht
  rw [(tTable e T).2]
  exact joinFour (flipUni.trans (smallIff (dualUpper ht)))

theorem prove_claim_7 : claim_7 := by
  intro X _ _ e S _ hs
  rw [(sTable e S).2]
  exact meetFour (smallIff hs)

theorem prove_claim_8 : claim_8 := by
  intro X _ _ e T _ ht
  rw [(tTable e T).1]
  exact joinFour (flipUni.trans (fullIff (dualUpper ht)))

omit [BoundedOrder L] in
theorem infLower (e : L) : Lower e (· ⊓ ·) :=
  ⟨fun a _ => lowInf a,fun _ _ => inf_comm ..,fun _ _ _ => inf_assoc ..,
   fun _ _ _ h => inf_le_inf_right _ h,fun a => inf_eq_right.mpr a⟩

omit [BoundedOrder L] in
theorem supUpper (e : L) : Upper e (· ⊔ ·) :=
  ⟨fun a _ => a.trans le_sup_left,fun _ _ => sup_comm ..,fun _ _ _ => sup_assoc ..,
   fun _ _ _ h => sup_le_sup h le_rfl,fun a => sup_eq_right.mpr a⟩

def claim_1 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (T : X → X → X),
  inside e → (∀ x y, off e x → off e y → off e (x ⊔ y)) → Lower e T →
  Uni e (fromT e T)

theorem prove_claim_1 : claim_1 := by
  intro X _ _ e T he h ht
  exact (prove_claim_8 X e T he ht).1.mpr (Or.inr fun x y a b => Or.inl (h x y a b))

noncomputable def printedS (e : L) (S : L → L → L) (x y : L) :=
  if x < e ∧ y < e then ⊥ else
  if e ≤ x ∧ e ≤ y then S x y else
  if x ≤ e ∧ off e y then y else
  if off e x ∧ y ≤ e then x else x ⊓ y

def claim_2 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (S : X → X → X),
  inside e → (∀ x y, off e x → off e y → off e (x ⊓ y)) → Upper e S →
  Uni e (printedS e S)

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let a : Bool × Bool := (true,false)
  let b : Bool × Bool := (false,true)
  have hin : inside a := ⟨lt_of_le_not_ge bot_le (by decide),lt_of_le_not_ge le_top (by decide)⟩
  have hb : off a b := by unfold off; decide
  have ho (x : Bool × Bool) (hx : off a x) : x = b := by
    rcases x with ⟨x,y⟩
    cases x <;> cases y <;> first | rfl | exact ((by unfold off; decide : ¬ off a _) hx).elim
  have cl : ∀ x y, off a x → off a y → off a (x ⊓ y) := by
    intro x y hx hy
    rw [ho x hx,ho y hy,inf_idem]
    exact hb
  have u := h _ a _ hin cl (supUpper a)
  have bad := u.monoR b ⊤ ⊥ le_top
  have h1 : ¬ off a ⊤ := fun t => t.2 le_top
  have h2 : ¬ off a ⊥ := fun t => t.1 bot_le
  have h3 : ¬ b < a := fun t => hb.1 t.le
  have h4 : ¬ (⊤ : Bool × Bool) < a := not_top_lt
  have h5 := hin.1.not_ge
  simp [printedS,h1,h2,h3,h4,h5,hb] at bad
  exact hb.1 (bad.le.trans bot_le)

def crossE (e x y : L) := x ≤ e ∧ e ≤ y ∨ e ≤ x ∧ y ≤ e

def printedTcases (e : L) (T U : L → L → L) : Prop :=
  ∀ x y,
  (x ≤ e ∧ y ≤ e → U x y = T x y) ∧
  (crossE e x y ∨ off e x ∧ off e y → U x y = x ⊔ y) ∧
  (x ≤ e ∧ off e y → U x y = y) ∧
  (off e x ∧ y ≤ e → U x y = x) ∧
  (¬ (x ≤ e ∧ y ≤ e) → ¬ (crossE e x y ∨ off e x ∧ off e y) →
    ¬ (x ≤ e ∧ off e y) → ¬ (off e x ∧ y ≤ e) → U x y = ⊤)

def printedScases (e : L) (S U : L → L → L) : Prop :=
  ∀ x y,
  (e ≤ x ∧ e ≤ y → U x y = S x y) ∧
  (crossE e x y ∨ off e x ∧ off e y → U x y = x ⊓ y) ∧
  (e ≤ x ∧ off e y → U x y = y) ∧
  (off e x ∧ e ≤ y → U x y = x) ∧
  (¬ (e ≤ x ∧ e ≤ y) → ¬ (crossE e x y ∨ off e x ∧ off e y) →
    ¬ (e ≤ x ∧ off e y) → ¬ (off e x ∧ e ≤ y) → U x y = ⊥)

def claim_3 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (T : X → X → X),
  inside e →
  ((∀ x y, off e x → off e y → e < x ⊔ y) ∨ (∀ x y, off e x → off e y → off e (x ⊔ y))) →
  Lower e T → ∃ U, printedTcases e T U ∧ Uni e U

def claim_4 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (S : X → X → X),
  inside e →
  ((∀ x y, off e x → off e y → x ⊓ y < e) ∨ (∀ x y, off e x → off e y → off e (x ⊓ y))) →
  Upper e S → ∃ U, printedScases e S U ∧ Uni e U

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  let e : Fin 3 := 1
  have hi : inside e := by unfold inside; decide
  obtain ⟨U,H,_⟩ := h (Fin 3) e _ hi
    (Or.inr fun x _ a _ => ((le_total x e).elim a.1 a.2).elim) (infLower e)
  have b := H ⊥ e
  have a := (b.1 ⟨bot_le,le_rfl⟩).symm.trans (b.2.1 (Or.inl (Or.inl ⟨bot_le,le_rfl⟩)))
  exact hi.1.ne (by simpa using a)

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  let e : Fin 3 := 1
  have hi : inside e := by unfold inside; decide
  obtain ⟨U,H,_⟩ := h (Fin 3) e _ hi
    (Or.inr fun x _ a _ => ((le_total x e).elim a.1 a.2).elim) (supUpper e)
  have b := H e ⊤
  have a := (b.1 ⟨le_rfl,le_top⟩).symm.trans (b.2.1 (Or.inl (Or.inl ⟨le_rfl,le_top⟩)))
  exact hi.2.ne (by simpa using a.symm)

def Pset (e x : L) : Prop := ⊥ < x ∧ x < e ∧ ∃ z, off e z ∧ x ≤ z
def emptyP (e : L) : Prop := ∀ x, ¬ Pset e x
def separated (e : L) : Prop := ∀ x y, off e x → ⊥ < y → y ≤ e → off y x

def vanishes (e : L) (T : L → L → L) : Prop :=
  emptyP e ∨ ∀ x y, Pset e x ∧ y < e ∨ x < e ∧ Pset e y → T x y = ⊥

theorem sepIff : emptyP e ↔ separated e := by
  constructor
  · intro h x y hx hy le
    refine ⟨fun a => hx.1 (a.trans le),fun a => h y ⟨hy,?_,x,hx,a⟩⟩
    exact lt_of_le_not_ge le (fun b => hx.2 (b.trans a))
  · rintro h y ⟨hy,le,x,hx,a⟩
    exact (h x y hx hy le.le).2 a

theorem sepStable (h : separated e) : stable e := by
  intro x y hx _
  by_cases a : x ⊓ y ≤ e
  · right
    by_contra hh
    exact (h x _ hx (bot_lt_iff_ne_bot.mpr hh) a).2 inf_le_left
  · exact Or.inl ⟨a,fun b => hx.2 (b.trans inf_le_left)⟩

theorem vanIff (ht : Lower e T) : lowZero e T ↔ vanishes e T := by
  constructor
  · intro h
    right
    rintro x y (⟨⟨_,hx,z,hz,a⟩,hy⟩|⟨hx,_,hy,z,hz,a⟩)
    · exact h x y z hx hy hz a
    · exact (ht.comm hx.le hy.le).trans (h y x z hy hx hz a)
  · intro h x y z hx hy hz hle
    by_cases hb : x = ⊥
    · exact le_bot_iff.mp (((tBound ht hx.le hy.le).trans inf_le_left).trans_eq hb)
    have p : Pset e x := ⟨bot_lt_iff_ne_bot.mpr hb,hx,z,hz,hle⟩
    exact h.elim (fun g => (g x p).elim) (fun g => g x y (Or.inl ⟨p,hy⟩))

def claim_9 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (T : X → X → X),
  inside e → separated e → Lower e T → Uni e (fromPair e T (· ⊔ ·))

def claim_10 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (S : X → X → X),
  inside e → separated e → Upper e S → Uni e (fromPair e (· ⊓ ·) S)

def claim_11 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (T : X → X → X),
  inside e → Lower e T →
  (Uni e (fromPair e T (· ⊔ ·)) ↔ vanishes e T ∧
    Set.image2 (· ⊓ ·) {x | off e x} {x | off e x} ⊆ {x | off e x ∨ x = ⊥})

def claim_12 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (S : X → X → X),
  inside e → Upper e S →
  (Uni e (fromPair e (· ⊓ ·) S) ↔ emptyP e) ∧ (emptyP e ↔ separated e)

theorem prove_claim_9 : claim_9 := by
  intro X _ _ e T _ h ht
  rw [pairTable ht (supUpper e)]
  exact (splitIff ht (supUpper e)).mpr
    ⟨(vanIff ht).mpr (Or.inl (sepIff.mpr h)),sepStable h⟩

theorem prove_claim_10 : claim_10 := by
  intro X _ _ e S _ h hs
  rw [pairTable (infLower e) hs]
  exact (splitIff (infLower e) hs).mpr
    ⟨(vanIff (infLower e)).mpr (Or.inl (sepIff.mpr h)),sepStable h⟩

theorem prove_claim_11 : claim_11 := by
  intro X _ _ e T _ ht
  rw [pairTable ht (supUpper e),splitIff ht (supUpper e),vanIff ht]
  apply and_congr_right
  intro _
  constructor
  · rintro h _ ⟨x,hx,y,hy,rfl⟩
    exact h x y hx hy
  · intro h x y hx hy
    exact h ⟨x,hx,y,hy,rfl⟩

theorem prove_claim_12 : claim_12 := by
  intro X _ _ e S he hs
  refine ⟨⟨?_,fun h => prove_claim_10 X e S he (sepIff.mp h) hs⟩,sepIff⟩
  rintro h x ⟨hx,le,z,hz,a⟩
  rw [pairTable (infLower e) hs] at h
  have t := pullZero (T := (· ⊓ ·)) h x x z le le hz a
  exact hx.ne (by simpa using t.symm)

end Audit.A4296
