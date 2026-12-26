import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9801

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

omit [BoundedOrder L] in
theorem infLower (e : L) : Lower e (· ⊓ ·) :=
  ⟨fun a _ => lowInf a,fun _ _ => inf_comm ..,fun _ _ _ => inf_assoc ..,
   fun _ _ _ h => inf_le_inf_right _ h,fun a => inf_eq_right.mpr a⟩

omit [BoundedOrder L] in

theorem supUpper (e : L) : Upper e (· ⊔ ·) :=
  ⟨fun a _ => a.trans le_sup_left,fun _ _ => sup_comm ..,fun _ _ _ => sup_assoc ..,
   fun _ _ _ h => sup_le_sup h le_rfl,fun a => sup_eq_right.mpr a⟩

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

-- The upper square and the four named exceptional regions are exactly
-- those of (5.2). The parameter B records the last line, on [0,e) squared.
noncomputable def rows52 (e : L) (S B : L → L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y
  else if e ≤ x ∧ off e y then y
  else if off e x ∧ e ≤ y then x
  else if x < e ∧ off e y ∨ off e x ∧ y < e then ⊥
  else if x < e ∧ e ≤ y ∨ e ≤ x ∧ y < e ∨ off e x ∧ off e y then x ⊓ y
  else B x y

theorem rowsBelow {B : L → L → L} (a : x < e) (b : y < e) :
    rows52 e S B x y = B x y := by
  simp [rows52,off,a.le,b.le,a.not_ge,b.not_ge]

theorem rowsCongr {B C : L → L → L}
    (p : ∀ x y, x < e → y < e → B x y = C x y) :
    rows52 e S B = rows52 e S C := by
  funext x y
  rcases parts e x with a|ax|a|a <;> rcases parts e y with b|byy|b|b <;>
    simp_all [rows52,off,lt_iff_le_not_ge]

theorem correctedRows (h : Upper e S) :
    rows52 e S (· ⊓ ·) = fromPair e (· ⊓ ·) S := by
  funext x y
  rcases parts e x with a|ax|a|a <;> rcases parts e y with b|byy|b|b <;>
    simp_all [rows52,fromPair,off,lt_iff_le_not_ge,h.unit]

-- Neutrality and monotonicity force this value on the lower square as
-- soon as one keeps the diagonal identity used at line 1835.
omit [BoundedOrder L] in
theorem forcedLower {V : L → L → L} (u : Uni e V)
    (diag : ∀ z, z < e → V z z = z) (a : x < e) (b : y < e) :
    V x y = x ⊓ y := by
  apply le_antisymm
  · exact le_inf ((u.monoR y e x b.le).trans_eq ((u.comm x e).trans (u.unit x)))
      ((u.mono x e y a.le).trans_eq (u.unit y))
  have p : x ⊓ y < e := lt_of_le_of_lt inf_le_left a
  exact (diag _ p).symm.le.trans ((u.mono _ x _ inf_le_left).trans (u.monoR _ y _ inf_le_right))

-- [REPAIR] TYPO_FIX: the otherwise branch of (5.2), L1448, prints join.
-- On [0,e) squared it must be meet to retain both the diagonal identity
-- of L1835 and the uninorm axioms (forcedLower). No other row is changed.
def claim_1 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (S : X → X → X),
  inside e → separated e → Upper e S → Uni e (rows52 e S (· ⊓ ·))

theorem prove_claim_1 : claim_1 := by
  intro X _ _ e S _ h hs
  rw [correctedRows hs,pairTable (infLower e) hs]
  exact (splitIff (infLower e) hs).mpr
    ⟨(vanIff (infLower e)).mpr (Or.inl (sepIff.mpr h)),sepStable h⟩

-- [REPAIR] TYPO_FIX: use the same last-line meet in (5.2), justified by
-- forcedLower above. The symbols X and L in Theorem 12 denote one lattice.
-- Retain all three equivalent clauses and the precise open interval in P.
def claim_2 : Prop := ∀ (X : Type) [Lattice X] [BoundedOrder X] (e : X) (S : X → X → X),
  inside e → Upper e S →
  (Uni e (rows52 e S (· ⊓ ·)) ↔ emptyP e) ∧ (emptyP e ↔ separated e)

theorem prove_claim_2 : claim_2 := by
  intro X _ _ e S he hs
  refine ⟨⟨?_,fun h => prove_claim_1 X e S he (sepIff.mp h) hs⟩,sepIff⟩
  rintro h x ⟨hx,le,z,hz,a⟩
  rw [correctedRows hs,pairTable (infLower e) hs] at h
  have t := pullZero (T := (· ⊓ ·)) h x x z le le hz a
  exact hx.ne (by simpa using t.symm)

-- Exact criterion for the literal join in the printed last line. This
-- auxiliary theorem distinguishes the two readings, including e an atom.
theorem printed_iff (he : inside e) (hs : Upper e S) :
    Uni e (rows52 e S (· ⊔ ·)) ↔ ∀ x, x < e → x = ⊥ := by
  constructor
  · intro h x hx
    have diag (z : L) (hz : z < e) : rows52 e S (· ⊔ ·) z z = z :=
      (rowsBelow hz hz).trans (sup_idem z)
    have t := forcedLower h diag he.1 hx
    simpa only [rowsBelow he.1 hx,bot_sup_eq,bot_inf_eq] using t
  intro q
  have g : rows52 e S (· ⊔ ·) = rows52 e S (· ⊓ ·) := by
    apply rowsCongr
    intro x y a b
    rw [q x a,q y b,sup_idem,inf_idem]
  rw [g]
  exact ((prove_claim_2 L e S he hs).1.mpr fun z hz => hz.1.ne' (q z hz.2.1))

end Audit.A9801
