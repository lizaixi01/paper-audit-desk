import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5556

open Set Filter Topology

structure Quan (Q : Type) [CompleteLattice Q] where
  m : Q → Q → Q
  e : Q
  r : Q → Q → Q
  unit : ∀ x, m e x = x
  com : ∀ x y, m x y = m y x
  asc : ∀ x y z, m (m x y) z = m x (m y z)
  adj : ∀ {x y z}, m x y ≤ z ↔ y ≤ r x z

variable {Q X Y Z : Type} [CompleteLattice Q] {K : Quan Q}

theorem Quan.one (k : Quan Q) (x : Q) : k.m x k.e = x := (k.com _ _).trans (k.unit _)

theorem Quan.gal (k : Quan Q) (x : Q) : GaloisConnection (k.m x) (k.r x) :=
  fun _ _ => k.adj

theorem Quan.mono (k : Quan Q) {x y z w : Q} (a : x ≤ y) (b : z ≤ w) :
    k.m x z ≤ k.m y w :=
  ((k.gal x).monotone_l b).trans (by rw [k.com, k.com y]; exact (k.gal _).monotone_l a)

theorem Quan.sup (k : Quan Q) {I : Sort*} (x : Q) (p : I → Q) :
    k.m x (⨆ i, p i) = ⨆ i, k.m x (p i) := (k.gal x).l_iSup

theorem Quan.sup' (k : Quan Q) {I : Sort*} (x : Q) (p : I → Q) :
    k.m (⨆ i, p i) x = ⨆ i, k.m (p i) x := by
  rw [k.com, k.sup]
  exact iSup_congr fun _ => k.com _ _

theorem Quan.swap (k : Quan Q) (x y z : Q) : k.m x (k.m y z) = k.m y (k.m x z) := by
  rw [← k.asc, k.com x, k.asc]

theorem Quan.cut (k : Quan Q) {x y z : Q} : k.m x y ≤ z ↔ x ≤ k.r y z := by
  rw [k.com, k.adj]

theorem Quan.hom (k : Quan Q) {x y : Q} : k.e ≤ k.r x y ↔ x ≤ y := by
  rw [← k.adj, k.one]

theorem Quan.ev (k : Quan Q) (x y : Q) : k.m x (k.r x y) ≤ y := k.adj.mpr le_rfl

theorem Quan.tr (k : Quan Q) (x y z : Q) : k.m (k.r x y) (k.r y z) ≤ k.r x z := by
  rw [← k.adj, ← k.asc]
  exact (k.mono (k.ev _ _) le_rfl).trans (k.ev _ _)

theorem Quan.flip (k : Quan Q) (x y z : Q) : k.m (k.m x y) z = k.m (k.m x z) y := by
  rw [k.asc, k.com y, k.asc]

theorem Quan.cur (k : Quan Q) (x y z : Q) : k.r (k.m x y) z = k.r x (k.r y z) := by
  apply eq_of_forall_le_iff
  intro t
  rw [← k.adj, ← k.adj, ← k.adj, k.asc, k.swap]

theorem Quan.re (k : Quan Q) (x : Q) : k.r k.e x = x := by
  apply eq_of_forall_le_iff
  intro y
  rw [← k.adj, k.unit]

theorem Quan.inf (k : Quan Q) {I : Sort*} (x : Q) (p : I → Q) :
    k.r x (⨅ i, p i) = ⨅ i, k.r x (p i) := (k.gal x).u_iInf

theorem Quan.rs (k : Quan Q) {I : Sort*} (x : Q) (p : I → Q) :
    k.r (⨆ i, p i) x = ⨅ i, k.r (p i) x := by
  apply eq_of_forall_le_iff
  intro y
  simp only [← k.adj, k.sup', iSup_le_iff, le_iInf_iff]

structure QOrd (k : Quan Q) (D : X → X → Q) : Prop where
  id : ∀ x, k.e ≤ D x x
  tr : ∀ x y z, k.m (D x y) (D y z) ≤ D x z

def QSep (k : Quan Q) (D : X → X → Q) : Prop :=
  ∀ {x y}, k.e ≤ D x y → k.e ≤ D y x → x = y

def QFun (D : X → X → Q) (E : Y → Y → Q) (f : X → Y) : Prop :=
  ∀ x y, D x y ≤ E (f x) (f y)

def QAdj (D : X → X → Q) (E : Y → Y → Q) (f : X → Y) (g : Y → X) : Prop :=
  ∀ x y, E (f x) y = D x (g y)

variable {D : X → X → Q} {E : Y → Y → Q} {F : Z → Z → Q}

theorem QOrd.op (d : QOrd K D) : QOrd K (flip D) :=
  ⟨d.id, fun x y z => (K.com _ _).le.trans (d.tr z y x)⟩

theorem Quan.ord (k : Quan Q) : QOrd k k.r :=
  ⟨fun _ => k.hom.mpr le_rfl, k.tr⟩

theorem Quan.sep (k : Quan Q) : QSep k k.r :=
  fun h j => le_antisymm (k.hom.mp h) (k.hom.mp j)

theorem QOrd.pre (d : QOrd K D) (f : Y → X) : QOrd K (fun x y => D (f x) (f y)) :=
  ⟨fun _ => d.id _, fun _ _ _ => d.tr _ _ _⟩

theorem QOrd.front (d : QOrd K D) {x y : X} (h : K.e ≤ D x y) (z : X) : D y z ≤ D x z :=
  (K.unit _).ge.trans ((K.mono h le_rfl).trans (d.tr _ _ _))

theorem QOrd.back (d : QOrd K D) {y z : X} (h : K.e ≤ D y z) (x : X) : D x y ≤ D x z :=
  (K.one _).ge.trans ((K.mono le_rfl h).trans (d.tr _ _ _))

theorem QOrd.ext (d : QOrd K D) (s : QSep K D) {x y : X} (h : ∀ z, D x z = D y z) :
    x = y := s ((d.id y).trans (h y).ge) ((d.id x).trans (h x).le)

theorem adj_iff (d : QOrd K D) (e : QOrd K E) (f : X → Y) (g : Y → X) :
    QAdj D E f g ↔ QFun D E f ∧ QFun E D g ∧ ∀ x y, K.e ≤ E (f x) y ↔ K.e ≤ D x (g y) := by
  constructor
  · intro h
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => by rw [h]⟩
    · rw [h]
      exact d.back ((e.id _).trans (h y _).le) _
    · rw [← h]
      exact e.front ((d.id _).trans (h (g x) x).ge) _
  · rintro ⟨u,v,h⟩ x y
    exact le_antisymm ((v _ _).trans (d.front ((h x _).mp (e.id _)) _))
      ((u _ _).trans (e.back ((h _ y).mpr (d.id _)) _))

def claim_1 : Prop :=
  ∀ {A B C : Type} [CompleteLattice A] (k : Quan A) (d : B → B → A) (e : C → C → A),
    QOrd k d → QOrd k e → ∀ f g, QAdj d e f g ↔
      QFun d e f ∧ QFun e d g ∧ ∀ x y, k.e ≤ e (f x) y ↔ k.e ≤ d x (g y)

theorem prove_claim_1 : claim_1 := fun _ _ _ d e => adj_iff d e

noncomputable def incQ (k : Quan Q) (p q : X → Q) : Q := ⨅ x, k.r (p x) (q x)

def LowerQ (k : Quan Q) (D : X → X → Q) (p : X → Q) : Prop :=
  ∀ x y, k.m (p y) (D x y) ≤ p x

def UpperQ (k : Quan Q) (D : X → X → Q) (p : X → Q) : Prop :=
  ∀ x y, k.m (p x) (D x y) ≤ p y

def yo (D : X → X → Q) (y x : X) : Q := D x y

theorem inc_iff {p q : X → Q} {t : Q} :
    t ≤ incQ K p q ↔ ∀ x, K.m (p x) t ≤ q x := by
  simp only [incQ, le_iInf_iff, K.adj]

theorem inc_one {p q : X → Q} : K.e ≤ incQ K p q ↔ p ≤ q := by
  simp only [inc_iff, K.one]
  rfl

theorem inc_at (k : Quan Q) (p q : X → Q) (i : X) :
    k.m (p i) (incQ k p q) ≤ q i := inc_iff.mp le_rfl i

theorem inc_ord (k : Quan Q) : QOrd k (incQ k (X := X)) := by
  refine ⟨fun _ => inc_one.mpr le_rfl, fun p q r => inc_iff.mpr fun i => ?_⟩
  rw [← k.asc]
  exact (k.mono (inc_at k p q i) le_rfl).trans (inc_at k q r i)

theorem QOrd.lower (d : QOrd K D) (a : X) : LowerQ K D (yo D a) :=
  fun x y => (K.com _ _).le.trans (d.tr x y a)

theorem QOrd.upper (d : QOrd K D) (a : X) : UpperQ K D (D a) := d.tr a

theorem yon (d : QOrd K D) {p : X → Q} (h : LowerQ K D p) (a : X) :
    incQ K (yo D a) p = p a := by
  refine le_antisymm ((K.unit _).ge.trans ((K.mono (d.id a) le_rfl).trans (inc_at K (yo D a) p a)))
    (inc_iff.mpr fun x => ?_)
  exact (K.com _ _).le.trans (h _ _)

def claim_2 : Prop := ∀ {A B : Type} [CompleteLattice A] (k : Quan A) (d : B → B → A),
    QOrd k d → ∀ p, LowerQ k d p → ∀ a, incQ k (yo d a) p = p a

theorem prove_claim_2 : claim_2 := fun _ _ d _ h => yon d h

noncomputable def pairing (k : Quan Q) (p q : X → Q) : Q := ⨆ x, k.m (p x) (q x)

theorem pair_at (k : Quan Q) (p q : X → Q) (x : X) : k.m (p x) (q x) ≤ pairing k p q :=
  le_iSup (fun i => k.m (p i) (q i)) x

theorem pair_symm (k : Quan Q) (p q : X → Q) : pairing k p q = pairing k q p :=
  iSup_congr fun _ => k.com _ _

theorem pair_mono {p q r s : X → Q} (a : p ≤ q) (b : r ≤ s) :
    pairing K p r ≤ pairing K q s :=
  iSup_mono fun i => K.mono (a i) (b i)

theorem pair_l (d : QOrd K D) {p : X → Q} (h : LowerQ K D p) (a : X) :
    pairing K p (D a) = p a :=
  le_antisymm (iSup_le fun _ => h _ _)
    ((K.one _).ge.trans ((K.mono le_rfl (d.id a)).trans (pair_at K p (D a) a)))

theorem pair_u (d : QOrd K D) {p : X → Q} (h : UpperQ K D p) (a : X) :
    pairing K (yo D a) p = p a := by
  rw [pair_symm]
  exact pair_l d.op (show LowerQ K (flip D) p from fun _ _ => h _ _) a

noncomputable def qPush (k : Quan Q) (E : Y → Y → Q) (f : X → Y) (p : X → Q) (y : Y) : Q :=
  ⨆ x, k.m (p x) (E y (f x))

theorem push_low (e : QOrd K E) (f : X → Y) (p : X → Q) : LowerQ K E (qPush K E f p) := by
  intro x y
  unfold qPush
  rw [K.sup']
  refine iSup_mono fun i => ?_
  rw [K.asc, K.com (E y _)]
  exact K.mono le_rfl (e.tr _ _ _)

theorem push_inc (e : QOrd K E) (f : X → Y) (p : X → Q) {q : Y → Q} (l : LowerQ K E q) :
    incQ K (qPush K E f p) q = incQ K p (q ∘ f) := by
  apply eq_of_forall_le_iff
  intro t
  rw [inc_iff, inc_iff]
  constructor
  · intro u x
    apply le_trans _ (u (f x))
    exact K.mono ((K.one _).ge.trans ((K.mono le_rfl (e.id _)).trans
      (le_iSup (fun i => K.m (p i) (E (f x) (f i))) x))) le_rfl
  · intro u y
    rw [qPush, K.sup']
    refine iSup_le fun i => ?_
    rw [K.flip]
    exact (K.mono (u i) le_rfl).trans (l _ _)

theorem push_pair (e : QOrd K E) (f : X → Y) (p : X → Q) {q : Y → Q} (u : UpperQ K E q) :
    pairing K (qPush K E f p) q = pairing K p (q ∘ f) := by
  unfold pairing qPush
  simp_rw [K.sup']
  rw [iSup_comm]
  refine iSup_congr fun i => ?_
  simp_rw [K.asc, ← K.sup]
  exact congrArg (K.m (p i)) (pair_u e u (f i))

def QS (k : Quan Q) (D : X → X → Q) (p : X → Q) (a : X) : Prop :=
  ∀ y, D a y = incQ k p (yo D y)

def QAll (k : Quan Q) (D : X → X → Q) : Prop :=
  ∀ p, LowerQ k D p → ∃ a, QS k D p a

def QComplete (k : Quan Q) (D : X → X → Q) : Prop := QOrd k D ∧ QSep k D ∧ QAll k D

theorem QS.ub (d : QOrd K D) {p : X → Q} {a : X} (h : QS K D p a) : p ≤ yo D a :=
  inc_one.mp ((d.id a).trans (h a).le)

theorem QS.unique (d : QOrd K D) (s : QSep K D) {p : X → Q} {a b : X}
    (h : QS K D p a) (h' : QS K D p b) : a = b :=
  d.ext s fun z => (h z).trans (h' z).symm

theorem QS.rep (d : QOrd K D) (a : X) : QS K D (yo D a) a :=
  fun y => (yon d (d.lower y) a).symm

theorem all_sums (d : QOrd K D) (c : QAll K D) {I : Type} (p : I → Q) (f : I → X) :
    ∃ a, ∀ y, D a y = ⨅ i, K.r (p i) (D (f i) y) := by
  obtain ⟨a,h⟩ := c _ (push_low d f p)
  exact ⟨a, fun y => (h y).trans (push_inc d f p (d.lower y))⟩

theorem all_lims (d : QOrd K D) (c : QAll K D) {I : Type} (p : I → Q) (f : I → X) :
    ∃ a, ∀ y, D y a = ⨅ i, K.r (p i) (D y (f i)) := by
  let w := fun y => ⨅ i, K.r (p i) (D y (f i))
  have hw : LowerQ K D w := by
    intro x y
    refine le_iInf fun i => K.adj.mp ?_
    rw [← K.asc]
    exact (K.mono (K.adj.mpr (iInf_le (fun j => K.r (p j) (D y (f j))) i)) le_rfl).trans
      ((K.com _ _).le.trans (d.tr _ _ _))
  obtain ⟨a,h⟩ := c w hw
  refine ⟨a, fun y => le_antisymm (le_iInf fun i => K.adj.mp ?_) (h.ub d y)⟩
  have t : p i ≤ D a (f i) := by
    rw [h]
    exact inc_iff.mpr fun x => K.cut.mpr (iInf_le (fun j => K.r (p j) (D x (f j))) i)
  exact (K.mono t le_rfl).trans ((K.com _ _).le.trans (d.tr _ _ _))

theorem all_dual (d : QOrd K D) (c : QAll K D) : QAll K (flip D) :=
  fun p _ => all_lims d c p id

theorem eval_sum (k : Quan Q) (p : X → Q) (f : X → Q) (y : Q) :
    k.r (pairing k p f) y = incQ k p (fun i => k.r (f i) y) := by
  rw [pairing, k.rs]
  exact iInf_congr fun i => k.cur _ _ _

theorem val_sup (k : Quan Q) (p : Q → Q) : QS k k.r p (pairing k p id) :=
  eval_sum k p id

theorem val_at (k : Quan Q) {p : Q → Q} (h : LowerQ k k.r p) : QS k k.r p (p k.e) := by
  have a := pair_l k.ord h k.e
  rw [show k.r k.e = id from funext k.re] at a
  rw [← a]
  exact val_sup k p

theorem qfinish (k : Quan Q) : QComplete k k.r :=
  ⟨k.ord,k.sep,fun p _ => ⟨_, val_sup k p⟩⟩

structure QMod (k : Quan Q) (X : Type) where
  le : X → X → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  anti : ∀ {x y}, le x y → le y x → x = y
  join : {I : Type} → (I → X) → X
  lub : ∀ {I : Type} (p : I → X) (x : X), le (join p) x ↔ ∀ i, le (p i) x
  act : Q → X → X
  unit : ∀ x, act k.e x = x
  assoc : ∀ r s x, act r (act s x) = act (k.m r s) x
  lin : ∀ {I : Type} (p : I → Q) (x : X), act (⨆ i, p i) x = join (fun i => act (p i) x)
  dist : ∀ {I : Type} (r : Q) (p : I → X), act r (join p) = join (fun i => act r (p i))

def LinearQ (A : QMod K X) (B : QMod K Y) (f : X → Y) : Prop :=
  (∀ {I : Type} (p : I → X), f (A.join p) = B.join (f ∘ p)) ∧
  ∀ r x, f (A.act r x) = B.act r (f x)

noncomputable def QMod.rel (A : QMod K X) (x y : X) : Q :=
  ⨆ r : {r : Q // A.le (A.act r x) y}, r.val

theorem QMod.jle (A : QMod K X) {I : Type} (p : I → X) (i : I) : A.le (p i) (A.join p) :=
  (A.lub p _).mp (A.refl _) i

theorem QMod.ext (A : QMod K X) {x y : X} (h : ∀ z, A.le x z ↔ A.le y z) : x = y :=
  A.anti ((h _).mpr (A.refl _)) ((h _).mp (A.refl _))

theorem QMod.act_mono (A : QMod K X) {r s : Q} (h : r ≤ s) (x : X) :
    A.le (A.act r x) (A.act s x) := by
  let f : Bool → Q := fun b => if b then r else s
  have a : iSup f = s := le_antisymm (iSup_le fun b => by cases b <;> simp [f,h]) (le_iSup f false)
  have u := A.jle (fun i => A.act (f i) x) true
  rw [← A.lin, a] at u
  exact u

theorem QMod.am (A : QMod K X) (r : Q) {x y : X} (h : A.le x y) : A.le (A.act r x) (A.act r y) := by
  let f : Bool → X := fun b => if b then x else y
  have a : A.join f = y := A.anti ((A.lub _ _).mpr fun b => by
    cases b
    · exact A.refl _
    · exact h) (A.jle f false)
  have u := A.jle (fun i => A.act r (f i)) true
  rw [← A.dist, a] at u
  exact u

theorem QMod.res (A : QMod K X) {r : Q} {x y : X} : r ≤ A.rel x y ↔ A.le (A.act r x) y := by
  constructor
  · intro h
    apply A.trans (A.act_mono h _)
    rw [rel, A.lin, A.lub]
    exact fun i => i.property
  · intro h
    exact le_iSup (fun i : {s : Q // A.le (A.act s x) y} => i.val) ⟨r,h⟩

theorem QMod.under (A : QMod K X) {x y : X} : K.e ≤ A.rel x y ↔ A.le x y := by
  rw [A.res, A.unit]

theorem QMod.ord (A : QMod K X) : QOrd K A.rel := by
  refine ⟨fun _ => A.under.mpr (A.refl _), fun x y z => A.res.mpr ?_⟩
  rw [K.com, ← A.assoc]
  exact A.trans (A.am _ (A.res.mp le_rfl)) (A.res.mp le_rfl)

theorem QMod.ten (A : QMod K X) (r : Q) (x y : X) :
    A.rel (A.act r x) y = K.r r (A.rel x y) := by
  apply eq_of_forall_le_iff
  intro t
  rw [A.res, A.assoc, K.com, ← K.adj, A.res]

theorem QMod.jrel (A : QMod K X) {I : Type} (p : I → X) (y : X) :
    A.rel (A.join p) y = ⨅ i, A.rel (p i) y := by
  apply eq_of_forall_le_iff
  intro t
  simp only [le_iInf_iff, A.res, A.dist, A.lub]

theorem QMod.complete (A : QMod K X) : QComplete K A.rel := by
  refine ⟨A.ord, fun h j => A.anti (A.under.mp h) (A.under.mp j),
    fun p _ => ⟨A.join (fun i => A.act (p i) i),fun y => ?_⟩⟩
  rw [A.jrel]
  exact iInf_congr fun _ => A.ten _ _ _

def Conforms (A : QMod K X) (D : X → X → Q) : Prop :=
  A.rel = D ∧ (∀ x y, A.le x y ↔ K.e ≤ D x y) ∧
    (∀ r x y, D (A.act r x) y = K.r r (D x y)) ∧
    ∀ {I : Type} (p : I → X) y, D (A.join p) y = ⨅ i, D (p i) y

theorem QMod.fits (A : QMod K X) : Conforms A A.rel :=
  ⟨rfl, fun _ _ => A.under.symm,A.ten, A.jrel⟩

theorem full_to_mod (h : QComplete K D) : ∃ A : QMod K X, Conforms A D := by
  obtain ⟨d,s,c⟩ := h
  have J : ∀ (I : Type) (p : I → X), ∃ a, ∀ y, D a y = ⨅ i, D (p i) y := by
    intro I p
    obtain ⟨a,u⟩ := all_sums d c (fun _ => K.e) p
    exact ⟨a,fun y => (u y).trans (iInf_congr fun _ => K.re _)⟩
  have T : ∀ r x, ∃ a, ∀ y, D a y = K.r r (D x y) := by
    intro r x
    obtain ⟨a,u⟩ := all_sums d c (fun _ : Unit => r) (fun _ => x)
    exact ⟨a,fun y => by simpa using u y⟩
  choose j hj using J
  choose t ht using T
  let A : QMod K X := {
    le := fun x y => K.e ≤ D x y
    refl := d.id
    trans := fun u v => u.trans (d.back v _)
    anti := s
    join := fun {I} => j I
    lub := fun p x => by rw [hj, le_iInf_iff]
    act := t
    unit := fun x => d.ext s fun y => by rw [ht,K.re]
    assoc := fun r v x => d.ext s fun y => by rw [ht, ht, ht, K.cur]
    lin := fun p x => d.ext s fun y => by simp only [ht, hj, K.rs]
    dist := fun r p => d.ext s fun y => by simp only [ht,hj,K.inf] }
  refine ⟨A, ?_, fun _ _ => Iff.rfl,ht,fun {_} => hj _⟩
  funext x y
  apply eq_of_forall_le_iff
  intro r
  rw [A.res]
  change K.e ≤ D (t r x) y ↔ _
  rw [ht, K.hom]

theorem linear_iff (A : QMod K X) (B : QMod K Y) (f : X → Y) :
    LinearQ A B f ↔ ∃ g, QAdj A.rel B.rel f g := by
  constructor
  · rintro ⟨j,a⟩
    let g : Y → X := fun y => A.join (fun x : {x // B.le (f x) y} => x.val)
    have m : ∀ x y, A.le x y → B.le (f x) (f y) := by
      intro x y h
      let p : Bool → X := fun b => if b then x else y
      have w : A.join p = y := A.anti ((A.lub _ _).mpr fun b => by
        cases b
        · exact A.refl _
        · exact h) (A.jle p false)
      have u := B.jle (f ∘ p) true
      rw [← j, w] at u
      exact u
    have w : ∀ x y, B.le (f x) y ↔ A.le x (g y) := by
      intro x y
      refine ⟨fun h => A.jle (fun u : {x // B.le (f x) y} => u.val) ⟨x,h⟩, fun h => B.trans (m _ _ h) ?_⟩
      rw [show g y = _ from rfl, j,B.lub]
      exact fun i => i.property
    refine ⟨g,fun x y => eq_of_forall_le_iff fun r => ?_⟩
    rw [A.res,B.res,← a,w]
  · rintro ⟨g,h⟩
    constructor
    · intro I p
      apply B.ord.ext B.complete.2.1
      intro y
      rw [h,A.jrel,B.jrel]
      exact iInf_congr fun _ => (h _ _).symm
    · intro r x
      apply B.ord.ext B.complete.2.1
      intro y
      rw [h,A.ten,B.ten,h]

theorem mod_unique (A B : QMod K X) (h : A.rel = B.rel) :
    A.le = B.le ∧ A.act = B.act ∧ ∀ {I : Type} (p : I → X), A.join p = B.join p := by
  refine ⟨funext fun x => funext fun y => propext (by rw [← A.under,h,B.under]), ?_, ?_⟩
  · funext r x
    apply A.ord.ext A.complete.2.1
    intro y
    rw [A.ten, h,B.ten]
  · intro I p
    apply A.ord.ext A.complete.2.1
    intro y
    rw [A.jrel,h,B.jrel]

theorem LinearQ.comp {A : QMod K X} {B : QMod K Y} {C : QMod K Z} {f : X → Y} {g : Y → Z}
    (h : LinearQ B C g) (j : LinearQ A B f) : LinearQ A C (g ∘ f) :=
  ⟨fun p => by simp only [Function.comp_apply,j.1,h.1]; rfl,
    fun _ _ => by simp only [Function.comp_apply,j.2,h.2]⟩

def claim_3 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R),
    (∀ {B : Type} (A : QMod k B), QComplete k A.rel ∧ Conforms A A.rel) ∧
    (∀ {B : Type} (D' : B → B → R), QComplete k D' → ∃ A : QMod k B, Conforms A D') ∧
    (∀ {B : Type} (A C : QMod k B), A.rel = C.rel →
      A.le = C.le ∧ A.act = C.act ∧ ∀ {I : Type} (p : I → B), A.join p = C.join p) ∧
    (∀ {B C : Type} (A : QMod k B) (A' : QMod k C) (f : B → C),
      LinearQ A A' f ↔ ∃ g, QAdj A.rel A'.rel f g) ∧
    (∀ {B : Type} (A : QMod k B), LinearQ A A id) ∧
    ∀ {B C H : Type} (a : QMod k B) (b : QMod k C) (c : QMod k H) (f : B → C) (g : C → H),
      LinearQ a b f → LinearQ b c g → LinearQ a c (g ∘ f)

theorem prove_claim_3 : claim_3 := by
  intro R _ k
  exact ⟨fun A => ⟨A.complete,A.fits⟩, fun _ => full_to_mod,mod_unique,linear_iff,
    fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,fun _ _ _ _ _ u v => v.comp u⟩

noncomputable def Quan.self (k : Quan Q) : QMod k Q where
  le := (· ≤ ·)
  refl := fun _ => le_rfl
  trans := le_trans
  anti := le_antisymm
  join := iSup
  lub := fun _ _ => iSup_le_iff
  act := k.m
  unit := k.unit
  assoc := fun _ _ _ => (k.asc _ _ _).symm
  lin := fun _ _ => k.sup' _ _
  dist := k.sup

def QMod.high (A : QMod K X) : X := A.join id

def QMod.meet (A : QMod K X) (x y : X) : X :=
  A.join (fun z : {z // A.le z x ∧ A.le z y} => z.val)

theorem QMod.le_high (A : QMod K X) (x : X) : A.le x A.high := A.jle id x

theorem QMod.glb (A : QMod K X) {x y z : X} :
    A.le z (A.meet x y) ↔ A.le z x ∧ A.le z y :=
  ⟨fun h => ⟨A.trans h ((A.lub _ _).mpr fun i => i.property.1),
    A.trans h ((A.lub _ _).mpr fun i => i.property.2)⟩,
    fun h => A.jle (fun w : {w // A.le w x ∧ A.le w y} => w.val) ⟨z,h⟩⟩

theorem Quan.high (k : Quan Q) : k.self.high = ⊤ :=
  top_unique (k.self.le_high ⊤)

theorem Quan.meet (k : Quan Q) (x y : Q) : k.self.meet x y = x ⊓ y :=
  eq_of_forall_le_iff fun _ => k.self.glb.trans le_inf_iff.symm

def FrameQ (A : QMod K X) (B : QMod K Y) (f : X → Y) : Prop :=
  LinearQ A B f ∧ f A.high = B.high ∧ ∀ x y, f (A.meet x y) = B.meet (f x) (f y)

abbrev Pt (A : QMod K X) := {p : X → Q // FrameQ A K.self p}

theorem FrameQ.comp {A : QMod K X} {B : QMod K Y} {C : QMod K Z} {f : X → Y} {g : Y → Z}
    (h : FrameQ B C g) (j : FrameQ A B f) : FrameQ A C (g ∘ f) :=
  ⟨h.1.comp j.1,by rw [Function.comp_apply,j.2.1,h.2.1],
    fun _ _ => by simp only [Function.comp_apply,j.2.2,h.2.2]⟩

theorem FrameQ.fid (A : QMod K X) : FrameQ A A id :=
  ⟨⟨fun _ => rfl,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩

structure QTop (k : Quan Q) (X : Type) where
  isO : (X → Q) → Prop
  high : isO ⊤
  meet : ∀ {p q}, isO p → isO q → isO (p ⊓ q)
  join : ∀ {I : Type} (p : I → X → Q), (∀ i, isO (p i)) → isO (fun x => ⨆ i, p i x)
  scal : ∀ r {p}, isO p → isO (fun x => k.m r (p x))

abbrev Opens (T : QTop K X) := {p : X → Q // T.isO p}

def ContQ (T : QTop K X) (S : QTop K Y) (f : X → Y) : Prop :=
  ∀ p, S.isO p → T.isO (p ∘ f)

theorem ContQ.comp {T : QTop K X} {S : QTop K Y} {R : QTop K Z} {f : X → Y} {g : Y → Z}
    (h : ContQ S R g) (j : ContQ T S f) : ContQ T R (g ∘ f) :=
  fun _ u => j _ (h _ u)

noncomputable def QTop.mod (T : QTop K X) : QMod K (Opens T) where
  le := fun p q => p.val ≤ q.val
  refl := fun _ => le_rfl
  trans := le_trans
  anti := fun u v => Subtype.ext (le_antisymm u v)
  join := fun p => ⟨fun x => ⨆ i, (p i).val x,T.join (fun i => (p i).val) (fun i => (p i).property)⟩
  lub := fun p _ => ⟨fun h i x => (le_iSup (fun j => (p j).val x) i).trans (h x),
    fun h x => iSup_le fun i => h i x⟩
  act := fun r p => ⟨fun x => K.m r (p.val x),T.scal r p.property⟩
  unit := fun _ => Subtype.ext (funext fun _ => K.unit _)
  assoc := fun _ _ _ => Subtype.ext (funext fun _ => (K.asc _ _ _).symm)
  lin := fun _ _ => Subtype.ext (funext fun _ => K.sup' _ _)
  dist := fun _ _ => Subtype.ext (funext fun _ => K.sup _ _)

theorem QTop.topval (T : QTop K X) : T.mod.high.val = ⊤ :=
  top_unique (T.mod.le_high ⟨_,T.high⟩)

theorem QTop.infval (T : QTop K X) (u v : Opens T) :
    (T.mod.meet u v).val = u.val ⊓ v.val := by
  have h := T.mod.glb.mp (T.mod.refl (T.mod.meet u v))
  exact le_antisymm (le_inf h.1 h.2)
    ((T.mod.glb (x := u) (y := v) (z := ⟨_,T.meet u.property v.property⟩)).mpr ⟨inf_le_left,inf_le_right⟩)

def QTop.eta (T : QTop K X) (x : X) : Pt T.mod :=
  ⟨fun p => p.val x,⟨⟨fun _ => rfl,fun _ _ => rfl⟩,
    by simp only [T.topval,K.high]; rfl,fun _ _ => by simp only [T.infval,K.meet]; rfl⟩⟩

def Sober (T : QTop K X) : Prop := ∀ p : Pt T.mod, ∃! x, ∀ u : Opens T, p.val u = u.val x

def SepTop (T : QTop K X) : Prop :=
  ∀ x y, x ≠ y → ∃ u : Opens T, u.val x ≠ u.val y

def hatQ (A : QMod K X) (x : X) (p : Pt A) : Q := p.val x

def Spec (A : QMod K X) : QTop K (Pt A) where
  isO := fun p => ∃ x, hatQ A x = p
  high := ⟨A.high,funext fun p => p.property.2.1.trans K.high⟩
  meet := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨A.meet x y,funext fun p => (p.property.2.2 x y).trans (K.meet _ _)⟩
  join := by
    intro I p h
    choose f hf using h
    exact ⟨A.join f,funext fun a => (a.property.1.1 f).trans
      (iSup_congr fun i => congrFun (hf i) a)⟩
  scal := by
    rintro r _ ⟨x,rfl⟩
    exact ⟨A.act r x,funext fun p => p.property.1.2 _ _⟩

variable {T : QTop K X} {S : QTop K Y} {A : QMod K X} {B : QMod K Y} {C : QMod K Z}

def pullQ {f : X → Y} (h : ContQ T S f) (p : Opens S) : Opens T :=
  ⟨p.val ∘ f,h _ p.property⟩

theorem pull_frame {f : X → Y} (h : ContQ T S f) : FrameQ S.mod T.mod (pullQ h) := by
  refine ⟨⟨fun _ => rfl,fun _ _ => rfl⟩,Subtype.ext ?_,fun p q => Subtype.ext ?_⟩
  · change S.mod.high.val ∘ f = _
    rw [S.topval,T.topval]
    rfl
  · change (S.mod.meet p q).val ∘ f = _
    rw [S.infval,T.infval]
    rfl

def specQ {f : X → Y} (h : FrameQ A B f) (p : Pt B) : Pt A :=
  ⟨p.val ∘ f,p.property.comp h⟩

theorem spec_cont {f : X → Y} (h : FrameQ A B f) : ContQ (Spec B) (Spec A) (specQ h) := by
  rintro _ ⟨a,rfl⟩
  exact ⟨f a,rfl⟩

def epsQ (A : QMod K X) (x : X) : Opens (Spec A) := ⟨hatQ A x,x,rfl⟩

theorem eps_frame (A : QMod K X) : FrameQ A (Spec A).mod (epsQ A) := by
  refine ⟨⟨fun p => Subtype.ext (funext fun i => i.property.1.1 p),
    fun r x => Subtype.ext (funext fun i => i.property.1.2 r x)⟩,
    Subtype.ext ?_,fun x y => Subtype.ext ?_⟩
  · rw [(Spec A).topval]
    exact funext fun p => p.property.2.1.trans K.high
  · rw [(Spec A).infval]
    exact funext fun p => (p.property.2.2 x y).trans (K.meet _ _)

theorem eta_cont (T : QTop K X) : ContQ T (Spec T.mod) T.eta := by
  rintro _ ⟨p,rfl⟩
  exact p.property

theorem eps_onto (A : QMod K X) : Function.Surjective (epsQ A) := by
  rintro ⟨p,x,rfl⟩
  exact ⟨x,rfl⟩

noncomputable def homAdj (T : QTop K X) (B : QMod K Y) :
    {f : Y → Opens T // FrameQ B T.mod f} ≃ {g : X → Pt B // ContQ T (Spec B) g} where
  toFun f := ⟨specQ f.property ∘ T.eta,(spec_cont f.property).comp (eta_cont T)⟩
  invFun g := ⟨pullQ g.property ∘ epsQ B,(pull_frame g.property).comp (eps_frame B)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hom_left {f : X → Y} (h : ContQ T S f)
    (a : {f : Z → Opens S // FrameQ C S.mod f}) :
    (homAdj T C ⟨pullQ h ∘ a.val,(pull_frame h).comp a.property⟩).val =
      (homAdj S C a).val ∘ f := rfl

theorem hom_right {f : Y → Z} (h : FrameQ B C f)
    (a : {g : Z → Opens T // FrameQ C T.mod g}) :
    (homAdj T B ⟨a.val ∘ f,a.property.comp h⟩).val = specQ h ∘ (homAdj T C a).val := rfl

def claim_4 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R),
    ∃ H : ∀ {U V : Type} (t : QTop k U) (b : QMod k V),
      {f : V → Opens t // FrameQ b t.mod f} ≃ {g : U → Pt b // ContQ t (Spec b) g},
    (∀ {U V W : Type} (t : QTop k U) (s : QTop k V) (c : QMod k W)
      (f : U → V) (h : ContQ t s f) (a : {f : W → Opens s // FrameQ c s.mod f}),
      (H t c ⟨pullQ h ∘ a.val,(pull_frame h).comp a.property⟩).val = (H s c a).val ∘ f) ∧
    (∀ {U V W : Type} (t : QTop k U) (b : QMod k V) (c : QMod k W)
      (f : V → W) (h : FrameQ b c f) (a : {g : W → Opens t // FrameQ c t.mod g}),
      (H t b ⟨a.val ∘ f,a.property.comp h⟩).val = specQ h ∘ (H t c a).val) ∧
    (∀ {U : Type} (t : QTop k U), (H t t.mod ⟨id, FrameQ.fid _⟩).val = t.eta) ∧
    ∀ {V : Type} (b : QMod k V), ((H (Spec b) b).symm ⟨id,fun _ h => h⟩).val = epsQ b

theorem prove_claim_4 : claim_4 := by
  intro R _ k
  exact ⟨homAdj,fun _ _ _ _ h => hom_left h,fun _ _ _ _ h => hom_right h,
    fun _ => rfl,fun _ => rfl⟩

theorem sep_iff (T : QTop K X) : SepTop T ↔ Function.Injective T.eta := by
  constructor
  · intro h x y e
    by_contra n
    obtain ⟨u,v⟩ := h x y n
    exact v (congrFun (congrArg Subtype.val e) u)
  · intro h x y n
    by_contra! g
    exact n (h (Subtype.ext (funext g)))

theorem sober_iff (T : QTop K X) : Sober T ↔ Function.Bijective T.eta := by
  constructor
  · intro h
    constructor
    · intro x y e
      obtain ⟨a,_,u⟩ := h (T.eta x)
      exact (u x (fun _ => rfl)).trans (u y (fun i => congrFun (congrArg Subtype.val e) i)).symm
    · intro p
      obtain ⟨a,hp,_⟩ := h p
      exact ⟨a,Subtype.ext (funext hp).symm⟩
  · rintro ⟨i,s⟩ p
    obtain ⟨a,rfl⟩ := s p
    exact ⟨a,fun _ => rfl, fun _ h => i (Subtype.ext (funext h).symm)⟩

theorem spec_sober (A : QMod K X) : Sober (Spec A) := by
  intro p
  let a := specQ (eps_frame A) p
  have h : ∀ u : Opens (Spec A), p.val u = u.val a := by
    intro u
    obtain ⟨b,rfl⟩ := eps_onto A u
    rfl
  exact ⟨a,h,fun _ g => Subtype.ext (funext fun x => (g (epsQ A x)).symm)⟩

def QHomeo (T : QTop K X) (S : QTop K Y) (f : X → Y) : Prop :=
  ContQ T S f ∧ ∃ g, ContQ S T g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f

theorem eta_iso (h : Sober T) : QHomeo T (Spec T.mod) T.eta := by
  let a := Equiv.ofBijective T.eta ((sober_iff T).mp h)
  refine ⟨eta_cont T,a.symm,?_,a.left_inv,a.right_inv⟩
  intro p hp
  refine ⟨⟨p,hp⟩,funext fun u => ?_⟩
  exact congrFun (congrArg Subtype.val (a.right_inv u).symm) ⟨p,hp⟩

def claim_5 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U) (b : QMod k V),
   (SepTop t ↔ Function.Injective t.eta) ∧
   (Sober t ↔ Function.Bijective t.eta) ∧ (Sober t → QHomeo t (Spec t.mod) t.eta) ∧
   Sober (Spec b) ∧ Sober (Spec t.mod)

theorem prove_claim_5 : claim_5 :=
  fun _ t b => ⟨sep_iff t,sober_iff t,eta_iso,spec_sober b,spec_sober _⟩

structure FlatQ (k : Quan Q) (D : X → X → Q) (p : X → Q) : Prop where
  low : LowerQ k D p
  inh : k.e ≤ ⨆ x, p x
  flat : ∀ {u v}, UpperQ k D u → UpperQ k D v →
    pairing k p (u ⊓ v) = pairing k p u ⊓ pairing k p v

def PrintedFlat (k : Quan Q) (D : X → X → Q) (p : X → Q) : Prop :=
  LowerQ k D p ∧ k.e ≤ ⨆ x, p x ∧ ∀ u v, UpperQ k D u → UpperQ k D v →
    pairing k p (u ⊓ v) = pairing k p u ⊓ pairing k p u

theorem const_up (e : K.e = ⊤) (D : X → X → Q) (x : Q) :
    UpperQ K D (fun _ => x) := by
  intro _ _
  exact (K.mono le_rfl (show _ ≤ K.e by rw [e]; exact le_top)).trans (K.one x).le

theorem up_top (k : Quan Q) (D : X → X → Q) : UpperQ k D ⊤ := fun _ _ => le_top

theorem up_inf {p q : X → Q} (h : UpperQ K D p) (g : UpperQ K D q) :
    UpperQ K D (p ⊓ q) := by
  intro x y
  exact le_inf ((K.mono inf_le_left le_rfl).trans (h x y))
    ((K.mono inf_le_right le_rfl).trans (g x y))

theorem up_sup {I : Type} (p : I → X → Q) (h : ∀ i, UpperQ K D (p i)) :
    UpperQ K D (fun x => ⨆ i, p i x) := by
  intro x y
  rw [K.sup']
  exact iSup_mono fun i => h i x y

theorem up_scale {p : X → Q} (h : UpperQ K D p) (r : Q) :
    UpperQ K D (fun x => K.m r (p x)) := by
  intro x y
  rw [K.asc]
  exact K.mono le_rfl (h _ _)

theorem up_pull {f : X → Y} (g : QFun D E f) {p : Y → Q} (h : UpperQ K E p) :
    UpperQ K D (p ∘ f) := fun x y => (K.mono le_rfl (g x y)).trans (h _ _)

theorem pair_sup (k : Quan Q) {I : Type} (p : X → Q) (u : I → X → Q) :
    pairing k p (fun x => ⨆ i, u i x) = ⨆ i, pairing k p (u i) := by
  unfold pairing
  simp_rw [k.sup]
  exact iSup_comm

theorem pair_scale (k : Quan Q) (p u : X → Q) (r : Q) :
    pairing k p (fun x => k.m r (u x)) = k.m r (pairing k p u) := by
  rw [pairing,pairing,k.sup]
  exact iSup_congr fun _ => k.swap _ _ _

theorem pair_high {p : X → Q} (h : K.e ≤ ⨆ x, p x) : pairing K p ⊤ = ⊤ := by
  apply top_unique
  rw [show pairing K p ⊤ = K.m (⨆ x, p x) ⊤ from (K.sup' _ p).symm]
  exact (K.unit _).ge.trans (K.mono h le_rfl)

theorem FlatQ.rep (d : QOrd K D) (a : X) : FlatQ K D (yo D a) := by
  refine ⟨d.lower _, (d.id a).trans (le_iSup (yo D a) a), ?_⟩
  intro u v g h
  rw [pair_u d (up_inf g h),pair_u d g,pair_u d h]
  rfl

theorem push_inh (e : QOrd K E) (f : X → Y) {p : X → Q}
    (h : K.e ≤ ⨆ i, p i) : K.e ≤ ⨆ y, qPush K E f p y := by
  refine h.trans (iSup_le fun i => le_iSup_of_le (f i) ?_)
  exact (K.one _).ge.trans (le_iSup_of_le i (K.mono le_rfl (e.id _)))

theorem FlatQ.image (e : QOrd K E) {f : X → Y} (g : QFun D E f) {p : X → Q}
    (h : FlatQ K D p) : FlatQ K E (qPush K E f p) := by
  refine ⟨push_low e f p,push_inh e f h.inh,?_⟩
  intro u v a b
  rw [push_pair e f p (up_inf a b),push_pair e f p a,push_pair e f p b]
  exact h.flat (up_pull g a) (up_pull g b)

theorem PrintedFlat.image (e : QOrd K E) {f : X → Y} (g : QFun D E f) {p : X → Q}
    (h : PrintedFlat K D p) : PrintedFlat K E (qPush K E f p) := by
  refine ⟨push_low e f p,push_inh e f h.2.1,?_⟩
  intro u v a b
  rw [push_pair e f p (up_inf a b),push_pair e f p a]
  exact h.2.2 _ _ (up_pull g a) (up_pull g b)

def claim_6 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (e : V → V → R),
   QOrd k d → QOrd k e → ∀ f, QFun d e f → ∀ p,
   (FlatQ k d p → FlatQ k e (qPush k e f p)) ∧
   (PrintedFlat k d p → PrintedFlat k e (qPush k e f p))

theorem prove_claim_6 : claim_6 :=
  fun _ _ _ _ e _ h _ => ⟨FlatQ.image e h,PrintedFlat.image e h⟩

theorem Quan.bot (k : Quan Q) (x : Q) : k.m ⊥ x = ⊥ := bot_unique (k.cut.mpr bot_le)

theorem PrintedFlat.trivial {p : X → Q} (h : PrintedFlat K D p) : (⊤ : Q) = ⊥ := by
  have b : UpperQ K D ⊥ := fun _ _ => (K.bot _).le
  have u := h.2.2 _ _ (up_top _ _) b
  rw [top_inf_eq,inf_idem,pair_high h.2.1,pair_symm] at u
  exact bot_unique (u.ge.trans (iSup_le fun _ => (K.bot _).le))

theorem PrintedFlat.standard {p : X → Q} (h : PrintedFlat K D p) : FlatQ K D p :=
  ⟨h.1,h.2.1,fun _ _ => le_antisymm (le_top.trans (h.trivial.le.trans bot_le))
    (le_top.trans (h.trivial.le.trans bot_le))⟩

noncomputable def omegaQ (T : QTop K X) (x y : X) : Q :=
  ⨅ u : Opens T, K.r (u.val x) (u.val y)

theorem omega_ord (T : QTop K X) : QOrd K (omegaQ T) :=
  (inc_ord K).pre (fun x (u : Opens T) => u.val x)

theorem omega_up (T : QTop K X) {p : X → Q} (h : T.isO p) : UpperQ K (omegaQ T) p :=
  fun x y => K.adj.mpr (iInf_le (fun u : Opens T => K.r (u.val x) (u.val y)) ⟨p,h⟩)

def FDc (k : Quan Q) (D : X → X → Q) : Prop :=
  ∀ p, FlatQ k D p → ∃ a, QS k D p a

def FDomain (k : Quan Q) (D : X → X → Q) : Prop :=
  QOrd k D ∧ QSep k D ∧ FDc k D ∧
   ∀ x, ∃ u, FlatQ k D u ∧ ∀ p a, FlatQ k D p → QS k D p a → incQ k u p = D x a

noncomputable def pairPoint (T : QTop K X) {p : X → Q} (h : FlatQ K (omegaQ T) p) : Pt T.mod := by
  refine ⟨fun u => pairing K p u.val,⟨⟨fun u => pair_sup K p (fun i => (u i).val),
    fun r u => pair_scale K p u.val r⟩,?_,?_⟩⟩
  · simp only [T.topval,K.high,pair_high h.inh]
  · intro u v
    simp only [T.infval,K.meet]
    exact h.flat (omega_up T u.property) (omega_up T v.property)

theorem sober_dc (h : Sober T) : FDc K (omegaQ T) := by
  intro p hp
  obtain ⟨a,ha,_⟩ := h (pairPoint T hp)
  have e : ∀ u : Opens T, u.val a = pairing K p u.val := fun u => (ha u).symm
  refine ⟨a,fun y => ?_⟩
  change (⨅ u : Opens T, K.r (u.val a) (u.val y)) =
    ⨅ x, K.r (p x) (⨅ u : Opens T, K.r (u.val x) (u.val y))
  simp_rw [e,eval_sum,incQ,K.inf]
  exact iInf_comm

def claim_7 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U), Sober t →
    FDc k (omegaQ t) ∧ ∀ p, PrintedFlat k (omegaQ t) p → ∃ a, QS k (omegaQ t) p a

theorem prove_claim_7 : claim_7 :=
  fun _ _ h => ⟨sober_dc h,fun _ u => sober_dc h _ u.standard⟩

noncomputable def mixQ (k : Quan Q) (p : X → Q) (w : X → Y → Q) (y : Y) : Q :=
  pairing k p (fun x => w x y)

theorem mix_inc (k : Quan Q) (p : X → Q) (w : X → Y → Q) (q : Y → Q) :
    incQ k (mixQ k p w) q = incQ k p (fun x => incQ k (w x) q) := by
  unfold incQ mixQ pairing
  simp_rw [k.rs,k.cur,k.inf]
  exact iInf_comm

theorem mix_pair (k : Quan Q) (p : X → Q) (w : X → Y → Q) (q : Y → Q) :
    pairing k (mixQ k p w) q = pairing k p (fun x => pairing k (w x) q) := by
  unfold mixQ pairing
  simp_rw [k.sup',k.asc,k.sup]
  exact iSup_comm

theorem mix_up {w : X → Y → Q} (m : QFun D (incQ K) w) (q : Y → Q) :
    UpperQ K D (fun x => pairing K (w x) q) := by
  intro x y
  unfold pairing
  rw [K.sup']
  refine iSup_mono fun i => ?_
  rw [K.flip]
  exact K.mono (inc_iff.mp (m x y) i) le_rfl

theorem mix_flat {p : X → Q} (h : FlatQ K D p) {w : X → Y → Q}
    (l : ∀ x, FlatQ K E (w x)) (m : QFun D (incQ K) w) : FlatQ K E (mixQ K p w) := by
  constructor
  · intro a b
    unfold mixQ pairing
    rw [K.sup']
    refine iSup_mono fun x => ?_
    rw [K.asc]
    exact K.mono le_rfl ((l x).low _ _)
  · refine h.inh.trans (iSup_le fun x => (K.one _).ge.trans ?_)
    apply le_trans (K.mono le_rfl (l x).inh)
    rw [K.sup]
    exact iSup_mono fun y => pair_at K p (fun i => w i y) x
  · intro u v a b
    rw [mix_pair,mix_pair,mix_pair]
    simp_rw [fun x => (l x).flat a b]
    exact h.flat (mix_up m u) (mix_up m v)

structure ApproxQ (k : Quan Q) (D : X → X → Q) (w : X → X → Q) : Prop where
  ord : QOrd k D
  sep : QSep k D
  dc : FDc k D
  ideal : ∀ x, FlatQ k D (w x)
  adj : ∀ x p a, FlatQ k D p → QS k D p a → incQ k (w x) p = D x a

theorem approx_iff : FDomain K D ↔ ∃ w, ApproxQ K D w := by
  constructor
  · rintro ⟨d,s,c,h⟩
    choose w hw hv using h
    exact ⟨w,d,s,c,hw,hv⟩
  · rintro ⟨w,h⟩
    exact ⟨h.ord,h.sep,h.dc,fun x => ⟨w x,h.ideal x,h.adj x⟩⟩

variable {W : X → X → Q}

theorem ApproxQ.sup (h : ApproxQ K D W) (x : X) : QS K D (W x) x :=
  fun y => (h.adj _ _ _ (FlatQ.rep h.ord y) (QS.rep h.ord y)).symm

theorem ApproxQ.full (h : ApproxQ K D W) (x y : X) : incQ K (W x) (W y) = D x y :=
  h.adj x _ _ (h.ideal y) (h.sup y)

theorem ApproxQ.up (h : ApproxQ K D W) (a : X) : UpperQ K D (yo W a) :=
  fun x y => inc_iff.mp (h.full x y).ge a

theorem ApproxQ.inter (h : ApproxQ K D W) {p : X → Q} {x : X}
    (u : FlatQ K D p) (a : QS K D p x) : mixQ K p W = W x := by
  have t := mix_flat u h.ideal (fun i j => (h.full i j).ge)
  have eq : ∀ q, FlatQ K D q → incQ K (mixQ K p W) q = incQ K (W x) q := by
    intro q l
    obtain ⟨b,g⟩ := h.dc _ l
    rw [mix_inc,h.adj _ _ _ l g,a]
    exact congrArg (incQ K p) (funext fun _ => h.adj _ _ _ l g)
  exact le_antisymm
    (inc_one.mp ((inc_ord K).id _ |>.trans (eq _ (h.ideal x)).ge))
    (inc_one.mp ((inc_ord K).id _ |>.trans (eq _ t).le))

def ScottQ (k : Quan Q) (D : X → X → Q) (u : X → Q) : Prop :=
  UpperQ k D u ∧ ∀ p a, FlatQ k D p → QS k D p a → u a ≤ pairing k p u

theorem pair_bound (d : QOrd K D) {p u : X → Q} {a : X} (h : QS K D p a) (g : UpperQ K D u) :
    pairing K p u ≤ u a := (pair_mono (K := K) (h.ub d) le_rfl).trans (pair_u d g a).le

theorem ScottQ.eq (d : QOrd K D) {u : X → Q} (s : ScottQ K D u) {p : X → Q} {a : X}
    (h : FlatQ K D p) (j : QS K D p a) : u a = pairing K p u :=
  le_antisymm (s.2 _ _ h j) (pair_bound d j s.1)

noncomputable def SigmaQ (k : Quan Q) (D : X → X → Q) : QTop k X where
  isO := ScottQ k D
  high := ⟨up_top _ _,fun _ _ h _ => (pair_high h.inh).ge⟩
  meet := fun u v => ⟨up_inf u.1 v.1, fun _ _ h j => by
    rw [h.flat u.1 v.1]
    exact inf_le_inf (u.2 _ _ h j) (v.2 _ _ h j)⟩
  join := fun p g => ⟨up_sup p (fun i => (g i).1), fun _ _ h j => by
    rw [pair_sup]
    exact iSup_mono fun i => (g i).2 _ _ h j⟩
  scal := fun r {_} g => ⟨up_scale g.1 r, fun _ _ h j => by
    rw [pair_scale]
    exact k.mono le_rfl (g.2 _ _ h j)⟩

theorem ApproxQ.basic (h : ApproxQ K D W) (a : X) : ScottQ K D (yo W a) :=
  ⟨h.up a,fun _ _ u j => (congrFun (h.inter u j) a).ge⟩

noncomputable def intQ (T : QTop K X) (u : X → Q) (x : X) : Q :=
  ⨆ p : {p : Opens T // p.val ≤ u}, p.val.val x

theorem int_open (T : QTop K X) (u : X → Q) : T.isO (intQ T u) :=
  T.join (fun p : {p : Opens T // p.val ≤ u} => p.val.val) (fun i => i.val.property)

theorem int_sub (T : QTop K X) (u : X → Q) : intQ T u ≤ u :=
  fun x => iSup_le fun p => p.property x

theorem int_le {u v : X → Q} (h : T.isO u) (l : u ≤ v) : u ≤ intQ T v :=
  fun x => le_iSup (fun p : {p : Opens T // p.val ≤ v} => p.val.val x) ⟨⟨u,h⟩,l⟩

theorem int_eq {u : X → Q} (h : T.isO u) : intQ T u = u :=
  le_antisymm (int_sub _ _) (int_le h le_rfl)

theorem int_mono {u v : X → Q} (l : u ≤ v) : intQ T u ≤ intQ T v :=
  int_le (int_open _ _) ((int_sub _ _).trans l)

theorem int_meet (T : QTop K X) (u v : X → Q) : intQ T (u ⊓ v) = intQ T u ⊓ intQ T v :=
  le_antisymm (le_inf (int_mono inf_le_left) (int_mono inf_le_right))
    (int_le (T.meet (int_open _ _) (int_open _ _)) (inf_le_inf (int_sub _ _) (int_sub _ _)))

theorem ApproxQ.basis (h : ApproxQ K D W) {u : X → Q} (a : UpperQ K D u) :
    intQ (SigmaQ K D) u = fun x => pairing K (W x) u := by
  refine le_antisymm ?_ (int_le ?_ (fun x => pair_bound h.ord (h.sup x) a))
  · have g : ScottQ K D (intQ (SigmaQ K D) u) := int_open (SigmaQ K D) u
    exact fun x => (g.eq h.ord (h.ideal x) (h.sup x)).le.trans (pair_mono le_rfl (int_sub _ _))
  · let s := SigmaQ K D
    apply s.join (fun i x => K.m (W x i) (u i))
    intro i
    have e : (fun x => K.m (W x i) (u i)) = (fun x => K.m (u i) (yo W i x)) :=
      funext fun _ => K.com _ _
    rw [e]
    exact s.scal _ (h.basic i)

theorem point_mono (p : Pt T.mod) {u v : Opens T} (l : u.val ≤ v.val) :
    p.val u ≤ p.val v := by
  have a : T.mod.meet u v = u := Subtype.ext ((T.infval u v).trans (inf_eq_left.mpr l))
  exact (inf_eq_left.mp (by rw [← K.meet,← p.property.2.2,a]))

theorem point_inc (p : Pt T.mod) {u v : Opens T} {r : Q}
    (h : ∀ x, K.m r (u.val x) ≤ v.val x) : K.m r (p.val u) ≤ p.val v := by
  have z : p.val (T.mod.act r u) = K.m r (p.val u) := p.property.1.2 _ _
  rw [← z]
  exact point_mono p h

def ApproxQ.elem (h : ApproxQ K D W) (i : X) : Opens (SigmaQ K D) :=
  ⟨yo W i,h.basic i⟩

noncomputable def oInt (T : QTop K X) (u : X → Q) : Opens T := ⟨_,int_open T u⟩

theorem ApproxQ.atpoint (h : ApproxQ K D W) (p : Pt (SigmaQ K D).mod) {u : X → Q}
    (a : UpperQ K D u) :
    p.val (oInt (SigmaQ K D) u) = pairing K (fun i => p.val (h.elem i)) u := by
  let T' := SigmaQ K D
  let g := fun i => T'.mod.act (u i) (h.elem i)
  have e : oInt T' u = T'.mod.join g := by
    apply Subtype.ext
    change intQ (SigmaQ K D) u = _
    rw [h.basis a]
    exact funext fun _ => iSup_congr fun _ => K.com _ _
  rw [e,p.property.1.1]
  exact iSup_congr fun i => (p.property.1.2 (u i) (h.elem i)).trans (K.com _ _)

theorem ApproxQ.pointflat (h : ApproxQ K D W) (e : K.e = ⊤) (p : Pt (SigmaQ K D).mod) :
    FlatQ K D (fun i => p.val (h.elem i)) := by
  let T' := SigmaQ K D
  constructor
  · intro x y
    rw [K.com]
    exact point_inc p fun i => (K.com _ _).le.trans ((h.ideal i).low _ _)
  · have a : T'.mod.join h.elem = T'.mod.high := by
      apply Subtype.ext
      rw [T'.topval]
      exact top_unique fun i => e.ge.trans (h.ideal i).inh
    exact e.le.trans ((p.property.2.1.trans K.high).ge.trans
      ((congrArg p.val a).ge.trans (p.property.1.1 h.elem).le))
  · intro u v a b
    have j : oInt T' (u ⊓ v) = T'.mod.meet (oInt T' u) (oInt T' v) :=
      Subtype.ext ((int_meet _ _ _).trans (T'.infval (oInt T' u) (oInt T' v)).symm)
    rw [← h.atpoint p (up_inf a b),← h.atpoint p a,← h.atpoint p b,j,p.property.2.2,K.meet]

theorem ApproxQ.sober (h : ApproxQ K D W) (e : K.e = ⊤) : Sober (SigmaQ K D) := by
  intro p
  obtain ⟨b,hb⟩ := h.dc _ (h.pointflat e p)
  have eq : ∀ u : Opens (SigmaQ K D), p.val u = u.val b := by
    intro u
    have s : ScottQ K D u.val := u.property
    have f : oInt (SigmaQ K D) u.val = u := Subtype.ext (int_eq u.property)
    exact (congrArg p.val f).symm.trans ((h.atpoint p s.1).trans
      (s.eq h.ord (h.pointflat e p) hb).symm)
  refine ⟨b,eq,fun a g => ?_⟩
  have f : W a = W b := funext fun i => (g (h.elem i)).symm.trans (eq _)
  exact QS.unique h.ord h.sep (h.sup a) (f.symm ▸ h.sup b)

def claim_8 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R),
    k.e = ⊤ → FDomain k d → Sober (SigmaQ k d)

theorem prove_claim_8 : claim_8 := by
  intro R U _ k d e h
  obtain ⟨_,u⟩ := approx_iff.mp h
  exact u.sober e

abbrev IdealsQ (k : Quan Q) (D : X → X → Q) := {p : X → Q // FlatQ k D p}

noncomputable def belowQ (k : Quan Q) (D : X → X → Q) (a x : X) : Q :=
  ⨅ p : IdealsQ k D, ⨅ b : {b // QS k D p.val b}, k.r (D x b.val) (p.val a)

theorem ApproxQ.below (h : ApproxQ K D W) (a x : X) : belowQ K D a x = W x a := by
  apply le_antisymm
  · refine le_trans (iInf_le _ (⟨W x,h.ideal x⟩ : IdealsQ K D))
      (le_trans (iInf_le _ (⟨x,h.sup x⟩ : {b // QS K D (W x) b})) ?_)
    change K.r (D x x) (W x a) ≤ W x a
    exact (K.unit _).ge.trans ((K.mono (h.ord.id x) le_rfl).trans (K.ev _ _))
  · refine le_iInf fun p => le_iInf fun b => K.adj.mp ?_
    rw [K.com,← h.adj _ _ _ p.property b.property]
    exact inc_at _ _ _ a

def claim_9 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R),
    FDomain k d → ∀ u, QFun d k.r u →
    intQ (SigmaQ k d) u = fun x => ⨆ a, k.m (belowQ k d a x) (u a)

theorem prove_claim_9 : claim_9 := by
  intro R U _ k d h u v
  obtain ⟨w,g⟩ := approx_iff.mp h
  rw [g.basis (show UpperQ k d u from fun x y => k.adj.mpr (v x y))]
  exact funext fun _ => iSup_congr fun _ => congrArg (fun z => k.m z _) (g.below _ _)
    |>.symm

abbrev U := ↥unitInterval

abbrev Op := U → U → U

structure PreT {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop where
  one : ∀ x, T x ⊤ = x
  comm : ∀ x y, T x y = T y x
  mono : ∀ {x y z w}, x ≤ z → y ≤ w → T x y ≤ T z w

structure Tri {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop
    extends PreT T where
  assoc : ∀ x y z, T (T x y) z = T x (T y z)

theorem PreT.unit {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊤ x = x := (h.comm _ _).trans (h.one _)

theorem PreT.fst {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ x := (h.mono le_rfl le_top).trans (h.one _).le

theorem PreT.snd {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ y := (h.comm _ _).le.trans (h.fst _ _)

theorem PreT.zero {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊥ x = ⊥ := bot_unique (h.fst _ _)

theorem PreT.zero' {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T x ⊥ = ⊥ := bot_unique (h.snd _ _)

def Cont (T : Op) : Prop := Continuous (Function.uncurry T)

def Increasing {X : Type} [LE X] (S : X → X → X) : Prop :=
  ∀ ⦃x y z w⦄, x ≤ z → y ≤ w → S x y ≤ S z w

def LC (T : Op) : Prop := ∀ x y, ContinuousWithinAt (fun r => T r y) (Iic x) x

theorem Cont.left {T : Op} (h : Cont T) : LC T := by
  intro x y
  exact (h.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousWithinAt

theorem down {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a < u, x < T a v := by
  have up : ⊥ < u := bot_lt_of_lt (h.trans_le (t.fst _ _))
  have := nhdsLT_neBot_of_exists_lt ⟨_, up⟩
  have hy := (continuousWithinAt_Iio_iff_Iic.mpr (c u v)).tendsto.eventually (eventually_gt_nhds h)
  exact (eventually_mem_nhdsWithin.and hy).exists

theorem down_both {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a b, a < u ∧ b < v ∧ x < T a b := by
  obtain ⟨a, au, xa⟩ := down t c h
  rw [t.comm] at xa
  obtain ⟨b, bv, xb⟩ := down t c xa
  exact ⟨a, b, au, bv, by rwa [t.comm]⟩

theorem lc_sup {T : Op} (t : Tri T) (c : LC T) {ι : Sort*} (p : ι → U) (v : U) :
    T (⨆ i, p i) v = ⨆ i, T (p i) v := by
  refine le_antisymm ?_ (iSup_le fun i => t.mono (le_iSup p i) le_rfl)
  by_contra! h
  obtain ⟨a, ha, xa⟩ := down t c h
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
  exact xa.not_ge (le_iSup_of_le i (t.mono hi.le le_rfl))

theorem lc_sup' {S : Op} (s : Tri S) (c : LC S) {ι : Sort*} (p : ι → U) (y : U) :
    S y (⨆ i, p i) = ⨆ i, S y (p i) := by
  rw [s.comm, lc_sup s c]
  exact iSup_congr fun _ => s.comm _ _

theorem min_tri : Tri (min : Op) := by
  refine ⟨⟨fun x => min_eq_left le_top, min_comm, min_le_min⟩, min_assoc⟩

theorem min_cont : Cont (min : Op) := continuous_fst.min continuous_snd

noncomputable def prodU : Op := fun x y => x * y

theorem prod_tri : Tri prodU := by
  refine ⟨⟨mul_one, mul_comm, ?_⟩, mul_assoc⟩
  intro x y u v h k
  exact mul_le_mul (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)
    y.property.1 u.property.1

theorem prod_cont : Cont prodU := by
  change Continuous (fun p : U × U => p.1 * p.2)
  exact continuous_fst.mul continuous_snd

noncomputable def luka : Op := fun x y => ⟨max 0 (x.val + y.val - 1), le_max_left _ _,
  max_le zero_le_one (by linarith [x.property.2, y.property.2])⟩

theorem luka_val (x y : U) : (luka x y).val = max 0 (x.val + y.val - 1) := rfl

theorem luka_tri : Tri luka := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change max 0 (x.val + 1 - 1) = x.val
    rw [add_sub_cancel_right, max_eq_right x.property.1]
  · intro x y
    apply Subtype.ext
    rw [luka_val, luka_val, add_comm]
  · intro x y u v h k
    change (luka x y).val ≤ (luka u v).val
    rw [luka_val, luka_val]
    exact max_le_max le_rfl (sub_le_sub_right (add_le_add
      (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)) _)
  intro x y z
  apply Subtype.ext
  simp only [luka_val, max_def]
  split_ifs <;> linarith [x.property.2, z.property.2]

theorem luka_cont : Cont luka := by
  unfold Cont Function.uncurry luka
  exact Continuous.subtype_mk (by fun_prop) _

structure Law (T : Op) : Prop extends Tri T where
  lc : LC T

theorem Tri.law {T : Op} (t : Tri T) (c : Cont T) : Law T := ⟨t,c.left⟩

theorem min_law : Law min := min_tri.law min_cont

noncomputable def res (T : Op) (a b : U) := ⨆ x, ⨆ (_ : T a x ≤ b), x

theorem Law.mulres {T : Op} (t : Law T) (x y : U) : T x (res T x y) ≤ y := by
  rw [res,lc_sup' t.toTri t.lc]
  exact iSup_le fun a => by rw [lc_sup' t.toTri t.lc];exact iSup_le fun h => h

theorem Law.gc {T : Op} (t : Law T) {a b c : U} : a ≤ res T b c ↔ T b a ≤ c :=
  ⟨fun h => (t.mono le_rfl h).trans (t.mulres _ _),fun h => le_iSup₂_of_le a h le_rfl⟩

theorem Law.adj {T : Op} (t : Law T) {a b c : U} : a ≤ res T b c ↔ T a b ≤ c := by
  rw [t.gc,t.comm]

theorem Law.rtop {T : Op} (t : Law T) {a b : U} : res T a b = ⊤ ↔ a ≤ b := by
  rw [← top_le_iff,t.gc,t.one]

theorem Law.rt {T : Op} (t : Law T) (a : U) : res T ⊤ a = a := by
  exact le_antisymm (by rw [← t.unit (res T ⊤ a)];exact t.mulres _ _)
    (t.gc.mpr (t.unit _).le)

theorem Law.rs {T : Op} (t : Law T) (a : U) : res T a a = ⊤ := t.rtop.mpr le_rfl

theorem Law.rmono {T : Op} (t : Law T) {a b x y : U} (p : a ≤ b) (q : x ≤ y) :
    res T b x ≤ res T a y := t.gc.mpr ((t.mono p le_rfl).trans ((t.mulres _ _).trans q))

theorem Law.right {T : Op} (t : Law T) (a b : U) : b ≤ res T a b :=
  t.gc.mpr (t.snd _ _)

theorem Law.chain {T : Op} (t : Law T) (a b c : U) :
    T (res T a b) (res T b c) ≤ res T a c := by
  rw [t.gc,← t.assoc]
  exact (t.mono (t.mulres _ _) le_rfl).trans (t.mulres _ _)

theorem Law.cast {T : Op} (t : Law T) (a b c : U) :
    res T (T a b) c = res T a (res T b c) := by
  refine eq_of_forall_le_iff fun x => ?_
  rw [t.gc,t.gc,t.gc,t.comm a b,t.assoc]

theorem Law.switch {T : Op} (t : Law T) (a b c : U) :
    res T a (res T b c) = res T b (res T a c) := by
  rw [← t.cast,← t.cast,t.comm]

theorem Law.rSup {T : Op} (t : Law T) {I : Sort*} (f : I → U) (a : U) :
    res T (⨆ i, f i) a = ⨅ i, res T (f i) a := by
  refine eq_of_forall_le_iff fun x => ?_
  simp only [t.gc,lc_sup t.toTri t.lc,iSup_le_iff,le_iInf_iff]

theorem Law.rInf {T : Op} (t : Law T) {I : Sort*} (f : I → U) (a : U) :
    res T a (⨅ i, f i) = ⨅ i, res T a (f i) := by
  refine eq_of_forall_le_iff fun x => ?_
  simp only [t.gc,le_iInf_iff]

theorem Cont.inf_nonempty {T : Op} (c : Cont T) (t : Tri T) {I : Type} [Nonempty I]
    (a : U) (f : I → U) : T a (⨅ i, f i) = ⨅ i, T a (f i) := by
  refine le_antisymm (le_iInf fun i => t.mono le_rfl (iInf_le _ i)) ?_
  rcases eq_or_lt_of_le (le_top : (⨅ i, f i) ≤ ⊤) with e|e
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact iInf_le_of_le i (t.mono le_rfl (le_top.trans e.ge))
  have := nhdsGT_neBot_of_exists_gt ⟨_,e⟩
  have m : Continuous (T a) := c.comp (continuous_const.prodMk continuous_id)
  apply ge_of_tendsto ((m.tendsto _).mono_left (nhdsWithin_le_nhds (s:=Ioi (⨅ i, f i))))
  filter_upwards [self_mem_nhdsWithin] with y k
  obtain ⟨i,p⟩ := iInf_lt_iff.mp (mem_Ioi.mp k)
  exact iInf_le_of_le i (t.mono le_rfl p.le)

theorem min_res {x y : U} : res min x y = if x ≤ y then ⊤ else y := by
  split
  · exact min_law.rtop.mpr ‹x ≤ y›
  exact le_antisymm ((min_le_iff.mp (min_law.mulres x y)).resolve_left ‹¬ x ≤ y›)
    (min_law.right _ _)

theorem divide {T : Op} (t : Tri T) (c : Cont T) {x y : U} (p : y ≤ x) :
    ∃ a, T x a = y := by
  have k : Continuous (T x) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,_,e⟩ := intermediate_value_Icc (bot_le : (⊥ : U) ≤ ⊤) k.continuousOn
    (show y ∈ Icc (T x ⊥) (T x ⊤) by rw [t.zero',t.one]; exact ⟨bot_le,p⟩)
  exact ⟨a,e⟩

theorem idem_mul {T : Op} (t : Tri T) (c : Cont T) {e x : U} (k : T e e = e) :
    T e x = min e x := by
  rcases le_total x e with h|h
  · obtain ⟨a,rfl⟩ := divide t c h
    rw [← t.assoc,k,min_eq_right h]
  exact (le_antisymm (t.fst _ _) (k.ge.trans (t.mono le_rfl h))).trans (min_eq_left h).symm

noncomputable def fixAt (T : Op) (x : U) := sInf {e | T e x = x}

theorem fix_mul {T : Op} (t : Tri T) (c : Cont T) (x : U) : T (fixAt T x) x = x :=
  IsClosed.sInf_mem (s:={e | T e x = x}) ⟨⊤,t.unit x⟩
    (isClosed_eq (c.comp (continuous_id.prodMk continuous_const)) continuous_const)

theorem fix_le {T : Op} {x a : U} (k : T a x = x) : fixAt T x ≤ a :=
  sInf_le (s:={e | T e x = x}) k

theorem fix_idem {T : Op} (t : Tri T) (c : Cont T) (x : U) :
    T (fixAt T x) (fixAt T x) = fixAt T x :=
  le_antisymm (t.fst _ _) (fix_le (by rw [t.assoc,fix_mul t c,fix_mul t c]))

def IdemT (T : Op) (x : U) := T x x = x

noncomputable def floorT (T : Op) (x : U) := sSup {a | IdemT T a ∧ a ≤ x}

theorem floor_spec {T : Op} (t : Tri T) (c : Cont T) (x : U) :
    IdemT T (floorT T x) ∧ floorT T x ≤ x := by
  have q : IsClosed {a | IdemT T a} := isClosed_eq
    (c.comp (continuous_id.prodMk continuous_id)) continuous_id
  exact IsClosed.sSup_mem (s:={a | IdemT T a ∧ a ≤ x}) ⟨⊥,t.zero _,bot_le⟩
    (q.inter isClosed_Iic)

theorem le_floor {T : Op} {a x : U} (k : IdemT T a) (j : a ≤ x) : a ≤ floorT T x :=
  le_sSup (s:={e | IdemT T e ∧ e ≤ x}) ⟨k,j⟩

theorem le_fix {T : Op} (t : Tri T) (c : Cont T) (x : U) : x ≤ fixAt T x :=
  (fix_mul t c x).ge.trans (t.fst _ _)

theorem fix_id {T : Op} (t : Tri T) (c : Cont T) {x y : U}
    (i : IdemT T y) (h : x ≤ y) : fixAt T x ≤ y :=
  fix_le ((idem_mul t c i).trans (min_eq_right h))

structure Block (T : Op) (a b : U) : Prop where
  left : IdemT T a
  right : IdemT T b
  lt : a < b
  gap : ∀ z, a < z → z < b → ¬ IdemT T z

structure Rigid (T : Op) (a b : U) : Prop extends Block T a b where
  nz : ∀ x y, a < x → a < y → a < T x y

theorem non_id {T : Op} (t : Tri T) (c : Cont T) {x : U} (h : ¬ IdemT T x) :
    floorT T x < x ∧ x < fixAt T x := by
  obtain ⟨k,w⟩ := floor_spec t c x
  refine ⟨lt_of_le_of_ne w (fun z => h (z ▸ k)),
    lt_of_le_of_ne (le_fix t c x) fun z => h ?_⟩
  rw [z];exact fix_idem t c _

theorem non_block {T : Op} (t : Tri T) (c : Cont T) {x : U} (h : ¬ IdemT T x) :
    Block T (floorT T x) (fixAt T x) := by
  obtain ⟨i,j⟩ := non_id t c h
  refine ⟨(floor_spec t c x).1,fix_idem t c _,i.trans j,fun y k w u => ?_⟩
  rcases le_total y x with v|v
  · exact k.not_ge (le_floor u v)
  exact w.not_ge (fix_id t c u v)

def ProductOn (T : Op) (a b : U) :=
  ∃ f : U → U, StrictMono f ∧ range f = Icc a b ∧ ∀ x y, T (f x) (f y) = f (prodU x y)

def ProductBlocks (T : Op) := ∀ x : U, ¬ IdemT T x → ⊥ < floorT T x →
  ProductOn T (floorT T x) (fixAt T x)

theorem prod_above {x y : U} (i : ⊥ < x) (j : ⊥ < y) : ⊥ < prodU x y :=
  mul_pos (show 0 < x.val from i) (show 0 < y.val from j)

theorem prod_block : Rigid prodU ⊥ ⊤ := by
  refine ⟨⟨prod_tri.zero _,prod_tri.one _,bot_lt_top,fun z p q e => ?_⟩,
    fun _ _ i j => prod_above i j⟩
  have k : z.val * z.val = z.val := congrArg Subtype.val e
  exact (mul_lt_of_lt_one_right (show 0 < z.val from p) (show z.val < 1 from q)).ne k

theorem product_nz {T : Op} {a b : U} (h : ProductOn T a b) (j : a < b)
    {x y : U} (u : x ∈ Ioc a b) (v : y ∈ Ioc a b) : a < T x y := by
  obtain ⟨f,k,w,t⟩ := h
  have l : a ≤ f ⊥ := (show f ⊥ ∈ Icc a b by rw [← w];exact mem_range_self _).1
  have e : f ⊥ ≤ a := by
    obtain ⟨r,rfl⟩ := show a ∈ range f by rw [w];exact ⟨le_rfl,j.le⟩
    exact k.monotone bot_le
  obtain ⟨p,rfl⟩ := show x ∈ range f by rw [w];exact ⟨u.1.le,u.2⟩
  obtain ⟨q,rfl⟩ := show y ∈ range f by rw [w];exact ⟨v.1.le,v.2⟩
  rw [t]
  exact l.trans_lt (k (prod_above (k.lt_iff_lt.mp (e.trans_lt u.1))
    (k.lt_iff_lt.mp (e.trans_lt v.1))))

theorem Block.decrease {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {x z : U} (m : a < x) (i : z < b) : T z x < x := by
  refine lt_of_le_of_ne (t.snd _ _) fun q => ?_
  exact h.gap _ (m.trans_le (le_fix t c x)) ((fix_le q).trans_lt i) (fix_idem t c _)

theorem Block.root {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {x : U} (k : x ∈ Ioo a b) : ∃ y ∈ Ioo a b, T y y = x := by
  have q : Continuous (fun y => T y y) := c.comp (continuous_id.prodMk continuous_id)
  obtain ⟨y,v,u⟩ := intermediate_value_Icc h.lt.le q.continuousOn
    (show x ∈ Icc (T a a) (T b b) from ⟨h.left.le.trans k.1.le,k.2.le.trans h.right.ge⟩)
  exact ⟨y,⟨k.1.trans_le (u.ge.trans (t.fst _ _)),lt_of_le_of_ne v.2 (by
    rintro rfl;exact k.2.ne (u.symm.trans h.right))⟩,u⟩

theorem Block.roots {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    (x : U) (i : a < x) (j : x < b) :
    ∃ f : ℕ → U, f 0 = x ∧ (∀ i, f i ∈ Ioo a b) ∧ (∀ i, T (f (i+1)) (f (i+1)) = f i) ∧
      (⨆ i, f i) = b := by
  choose g d using (show ∀ x : Ioo a b, ∃ y : Ioo a b, T y.val y.val = x.val by
    intro x
    obtain ⟨y,i,j⟩ := h.root t c x.property
    exact ⟨⟨y,i⟩,j⟩)
  let v : ℕ → Ioo a b := Nat.rec ⟨x,i,j⟩ fun _ y => g y
  let f n := (v n).val
  have r (n : ℕ) : T (f (n+1)) (f (n+1)) = f n := d (v n)
  refine ⟨f,rfl,fun n => (v n).property,r,?_⟩
  let y := ⨆ n, f n
  have w : y ≤ b := iSup_le fun n => (v n).property.2.le
  have m : a < y := i.trans_le (le_iSup f 0)
  refine lt_or_eq_of_le w |>.resolve_left fun k => h.gap _ m k
    (le_antisymm (t.fst _ _) (iSup_le fun n => ?_))
  exact (r n).ge.trans (t.mono (le_iSup f (n+1)) (le_iSup f (n+1)))

noncomputable def iterT (T : Op) (b z : U) : ℕ → U
  | 0 => b
  | n + 1 => T z (iterT T b z n)

theorem iterT_bound {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T)
    {z : U} (k : a < z) (n : ℕ) : iterT T b z n ∈ Ioc a b := by
  induction n with
  | zero => exact ⟨h.lt,le_rfl⟩
  | succ n s => exact ⟨h.nz _ _ k s.1,(t.snd _ _).trans s.2⟩

theorem iterT_box {T : Op} {a b : U} (h : Block T a b) (t : Tri T)
    {z : U} (k : a < z) (n : ℕ) : iterT T b z n ∈ Icc a b := by
  induction n with
  | zero => exact ⟨h.lt.le,le_rfl⟩
  | succ n s => exact ⟨h.left.ge.trans (t.mono k.le s.1),(t.snd _ _).trans s.2⟩

theorem iterT_add {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : a < z) (n m : ℕ) :
    iterT T b z (n+m) = T (iterT T b z n) (iterT T b z m) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,iterT,idem_mul t c h.right,min_eq_right (iterT_box h t k _).2]
  | succ n s => rw [Nat.succ_add,iterT,iterT,t.assoc,s]

theorem iterT_twice {T : Op} (t : Tri T) {z w b : U} (r : T w w = z) (k : ℕ) :
    iterT T b z k = iterT T b w (k*2) := by
  induction k with
  | zero => rfl
  | succ n v =>
    rw [Nat.succ_mul]
    change T z (iterT T b z n) = T w (T w (iterT T b w (n*2)))
    rw [← t.assoc,r,v]

theorem iterT_anti {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) : StrictAnti (iterT T b z) :=
  strictAnti_nat_of_succ_lt fun n => h.toBlock.decrease t c (iterT_bound h t k.1 n).1 k.2

theorem iterT_limit {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) : (⨅ n, iterT T b z n) = a := by
  let y := ⨅ n, iterT T b z n
  refine le_antisymm (le_of_not_gt fun e => (h.decrease t c e k.2).not_ge ?_)
    (le_iInf fun i => (iterT_box h t k.1 i).1)
  rw [c.inf_nonempty t]
  exact le_iInf fun i => iInf_le (iterT T b z) (i+1)

abbrev PairN := ℕ × ℕ

def sumN (i j : PairN) : PairN := (i.1 + j.1, i.2 * 2^j.1 + j.2 * 2^i.1)

def beforeN (i j : PairN) : Prop := j.2 * 2^i.1 ≤ i.2 * 2^j.1

structure Scale (T : Op) (a b : U) (f : PairN → U) (rel : PairN → PairN → Prop) : Prop where
  mem : ∀ i, f i ∈ Icc a b
  order : ∀ i j, f i ≤ f j ↔ rel i j
  add : ∀ i j, T (f i) (f j) = f (sumN i j)
  dense : ∀ x y : U, a ≤ x → x < y → y ≤ b → ∃ i, x < f i ∧ f i < y

theorem make_scale {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T) :
    ∃ f : PairN → U, Scale T a b f beforeN := by
  obtain ⟨x,i,j⟩ := exists_between h.lt
  obtain ⟨g,_,m,q,e⟩ := h.toBlock.roots t c x i j
  let f : PairN → U := fun i => iterT T b (g i.1) i.2
  have d (n k r : ℕ) : iterT T b (g n) k = iterT T b (g (n+r)) (k*2^r) := by
    induction r with
    | zero => rw [pow_zero,mul_one,Nat.add_zero]
    | succ r v =>
      rw [v,pow_succ,← mul_assoc,← Nat.add_assoc]
      exact iterT_twice t (q _) _
  refine ⟨f,fun i => iterT_box h.toBlock t (m _).1 _,?_,?_,?_⟩
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change iterT T b (g n) k ≤ iterT T b (g r) w ↔ _
    rw [d n k r,d r w n,Nat.add_comm r n,(iterT_anti h t c (m _)).le_iff_ge]
    rfl
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change T (iterT T b (g n) k) (iterT T b (g r) w) = _
    rw [d n k r,d r w n,Nat.add_comm r n,← iterT_add h.toBlock t c (m _).1]
    rfl
  intro x y l v w
  have p : x < T (⨆ n, g n) y := by
    rw [e,idem_mul t c h.right,min_eq_right w];exact v
  rw [lc_sup t c.left] at p
  obtain ⟨n,k⟩ := lt_iSup_iff.mp p
  obtain ⟨u,i⟩ := iInf_lt_iff.mp ((iterT_limit h.toBlock t c (m n)).trans_lt (l.trans_lt v))
  have j : ∃ r, iterT T b (g n) r < y := ⟨u,i⟩
  have r := Nat.find_spec j
  obtain ⟨o,s⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find j ≠ 0 from by
    intro z;rw [z] at r;exact w.not_gt r)
  have a' := le_of_not_gt (Nat.find_min j (show o < Nat.find j by rw [s];exact Nat.lt_succ_self _))
  rw [s] at r
  exact ⟨(n,o+1),k.trans_le (t.mono le_rfl a'),r⟩

noncomputable def extendS (c : U) (f g : PairN → U) (x : U) : U :=
  max c (⨆ i, ⨆ _ : f i ≤ x, g i)

theorem extend_mono {c : U} {f g : PairN → U} : Monotone (extendS c f g) := by
  intro x y w
  exact max_le_max le_rfl (iSup_mono fun i => iSup_le fun p =>
    le_iSup_of_le (p.trans w) le_rfl)

theorem extend_mem {S : Op} {c d : U} {f g : PairN → U} {rel : PairN → PairN → Prop} (q : Scale S c d g rel)
    (x : U) : extendS c f g x ∈ Icc c d :=
  ⟨le_max_left _ _,max_le ((q.mem (0,0)).1.trans (q.mem _).2)
    (iSup_le fun i => iSup_le fun _ => (q.mem i).2)⟩

theorem extend_grid {T S : Op} {a b c d : U} {f g : PairN → U}
    {rel : PairN → PairN → Prop} (p : Scale T a b f rel) (q : Scale S c d g rel) (i : PairN) :
    extendS c f g (f i) = g i :=
  le_antisymm (max_le (q.mem i).1 (iSup_le fun j => iSup_le fun h =>
    (q.order j i).mpr ((p.order j i).mp h)))
    (le_max_of_le_right (le_iSup₂_of_le i le_rfl le_rfl))

theorem extend_lt {T S : Op} {a b c d : U} {f g : PairN → U}
    {rel : PairN → PairN → Prop} (p : Scale T a b f rel) (q : Scale S c d g rel) {x y : U} (k : a ≤ x) (h : x < y) (l : y ≤ b) :
    extendS c f g x < extendS c f g y := by
  obtain ⟨i,u,v⟩ := p.dense _ _ k h l
  obtain ⟨j,w,z⟩ := p.dense _ _ (p.mem i).1 v l
  refine lt_of_le_of_lt (extend_mono u.le) (lt_of_lt_of_le ?_ (extend_mono z.le))
  rw [extend_grid p q,extend_grid p q]
  exact lt_of_not_ge fun t => w.not_ge ((p.order j i).mpr ((q.order j i).mp t))

theorem extend_inv {T S : Op} {a b c d : U} {f g : PairN → U}
    {rel : PairN → PairN → Prop} (p : Scale T a b f rel) (q : Scale S c d g rel) {x : U} (k : x ∈ Icc a b) :
    extendS a g f (extendS c f g x) = x := by
  have m : Monotone (fun x => extendS a g f (extendS c f g x)) := extend_mono.comp extend_mono
  have v (i) : extendS a g f (extendS c f g (f i)) = f i := by
    rw [extend_grid p q,extend_grid q p]
  have w := extend_mem (f:=g) p (extendS c f g x)
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨i,l,n⟩ := p.dense _ _ k.1 h w.2
    exact n.not_ge ((m l.le).trans_eq (v i))
  obtain ⟨i,l,n⟩ := p.dense _ _ w.1 h k.2
  exact l.not_ge ((v i).ge.trans (m n.le))

theorem extend_mul_le {T S : Op} {a b c d : U} {f g : PairN → U}
    (t : Tri T) (s : Law S) {rel : PairN → PairN → Prop} (p : Scale T a b f rel) (q : Scale S c d g rel) (x y : U) :
    S (extendS c f g x) (extendS c f g y) ≤ extendS c f g (T x y) := by
  let l := extendS c f g (T x y)
  have k : c ≤ l := le_max_left _ _
  unfold extendS
  rw [(show Monotone (fun v => S v (max c _)) from
    fun _ _ h => s.mono h le_rfl).map_max]
  refine max_le ((s.fst _ _).trans k) ?_
  rw [lc_sup s.toTri s.lc]
  refine iSup_le fun i => ?_
  rw [lc_sup s.toTri s.lc]
  refine iSup_le fun h => ?_
  rw [(show Monotone (S (g i)) from fun _ _ v => s.mono le_rfl v).map_max]
  refine max_le ((s.snd _ _).trans k) ?_
  rw [lc_sup' s.toTri s.lc]
  refine iSup_le fun j => ?_
  rw [lc_sup' s.toTri s.lc]
  refine iSup_le fun m => ?_
  rw [q.add,← extend_grid p q]
  exact extend_mono ((p.add _ _).ge.trans (t.mono h m))

theorem product_rep {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T) :
    ProductOn T a b := by
  obtain ⟨f,p⟩ := make_scale prod_block prod_tri prod_cont
  obtain ⟨g,q⟩ := make_scale h t c
  refine ⟨extendS a f g,fun _ _ k => extend_lt p q bot_le k le_top,?_,fun x y =>
    le_antisymm (extend_mul_le prod_tri (t.law c) p q x y) ?_⟩
  · refine Set.Subset.antisymm ?_ fun x k => ⟨_,extend_inv q p k⟩
    rintro _ ⟨x,rfl⟩
    exact extend_mem q x
  have w := extend_mul_le t (prod_tri.law prod_cont) q p (extendS a f g x) (extendS a f g y)
  rw [extend_inv p q (show x ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩),
    extend_inv p q (show y ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩)] at w
  have k : T (extendS a f g x) (extendS a f g y) ∈ Icc a b :=
    ⟨h.left.ge.trans (t.mono (extend_mem q x).1 (extend_mem q y).1),
      (t.fst _ _).trans (extend_mem q x).2⟩
  exact (extend_mono w).trans_eq (extend_inv q p k)

noncomputable def negU (x : U) : U :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

theorem prod_res (x y : U) :
    (res prodU x y).val = if x ≤ y then 1 else y.val/x.val := by
  have t := prod_tri.law prod_cont
  split
  · rw [t.rtop.mpr (by assumption)];rfl
  rename_i q
  have p : y.val < x.val := lt_of_not_ge (show ¬ x.val ≤ y.val from q)
  have i := y.property.1.trans_lt p
  let z : U := ⟨y.val / x.val,div_nonneg y.property.1 i.le,(div_le_one i).mpr p.le⟩
  refine le_antisymm ((le_div_iff₀ i).mpr ?_) (show z ≤ res prodU x y from t.adj.mpr ?_)
  · exact (show prodU (res prodU x y) x ≤ y from t.adj.mp le_rfl)
  exact (show y.val / x.val * x.val ≤ y.val from (div_mul_cancel₀ _ i.ne').le)

theorem luka_res (x y : U) : (res luka x y).val = min 1 (1-x.val+y.val) := by
  have t := luka_tri.law luka_cont
  have q := (res luka x y).property
  have k : max 0 (x.val+(res luka x y).val-1) ≤ y.val := t.mulres x y
  have a : 0 ≤ 1-x.val+y.val := add_nonneg (sub_nonneg.mpr x.property.2) y.property.1
  let z : U := ⟨min 1 (1-x.val+y.val),le_min zero_le_one a,min_le_left _ _⟩
  refine le_antisymm (le_min q.2 (by linarith [(max_le_iff.mp k).2]))
    (show z ≤ res luka x y from t.gc.mpr ?_)
  change max 0 (x.val+min 1 (1-x.val+y.val)-1) ≤ y.val
  exact max_le y.property.1 (by linarith [min_le_right (1:ℝ) (1-x.val+y.val)])

def Falls (T : Op) (a b : U) := Block T a b ∧ ∃ x ∈ Ioo a b, T x x = a

theorem falls_of_not_rigid {T : Op} {a b : U} (h : Block T a b) (t : Tri T)
    (k : ¬ Rigid T a b) : Falls T a b := by
  have m : ¬ ∀ x y, a < x → a < y → a < T x y := fun p => k ⟨h,p⟩
  push Not at m
  obtain ⟨x,y,i,j,q⟩ := m
  have w := lt_min i j
  have o := (t.mono (min_le_left x y) (min_le_right x y)).trans q
  have v : min x y < b := lt_of_not_ge fun r =>
    h.lt.not_ge (h.right.ge.trans ((t.mono r r).trans o))
  exact ⟨h,_,⟨w,v⟩,le_antisymm o (h.left.ge.trans (t.mono w.le w.le))⟩

theorem Block.strict {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {x y z : U} (p : a < T x y) (i : x < z) (j : z ≤ b) : T x y < T z y := by
  obtain ⟨d,q⟩ := divide t c i.le
  have k : d < b := lt_of_not_ge fun g => i.not_ge (by
    rw [← q,t.comm];exact ((idem_mul t c h.right).trans (min_eq_right j)).ge.trans (t.mono g le_rfl))
  have m := h.decrease t c (p.trans_le (t.mono i.le le_rfl)) k
  rwa [← t.assoc,t.comm d z,q] at m

theorem zero_root {T : Op} {a b : U} (h : Falls T a b) (t : Tri T) (c : Cont T) :
    ∃ z ∈ Ioo a b, T z z = a ∧ ∀ y, z < y → y ≤ b → a < T z y := by
  obtain ⟨l,x,p,e⟩ := h
  let S := {y | T y y = a}
  have u : IsClosed S := isClosed_eq (c.comp (continuous_id.prodMk continuous_id)) continuous_const
  let z := sSup S
  have i : a < z := p.1.trans_le (le_sSup (s:=S) e)
  have j : T z z = a := u.sSup_mem ⟨x,e⟩
  have k : z < b := lt_of_not_ge fun q =>
    l.lt.not_ge (l.right.ge.trans ((t.mono q q).trans_eq j))
  refine ⟨z,⟨i,k⟩,j,fun y w g => lt_of_not_ge fun o => ?_⟩
  obtain ⟨d,m⟩ := divide t c w.le
  have dl : a < d := i.trans_le (m.ge.trans (t.snd _ _))
  have dr : d < b := lt_of_not_ge fun q => w.not_ge (by
    have v : T b y = y := (idem_mul t c l.right).trans (min_eq_right g)
    exact v.ge.trans ((t.mono q le_rfl).trans_eq ((t.comm d y).trans m)))
  obtain ⟨r,hr,eq⟩ := l.root t c ⟨dl,dr⟩
  have rd : d < r := by
    have f := l.decrease t c hr.1 hr.2
    rwa [eq] at f
  have v : z < T r y :=
    ((t.comm d y).trans m).symm.trans_lt (l.strict t c
      (by rw [t.comm d y,m];exact i) rd hr.2.le)
  have z' : T (T r y) (T r y) = a := by
    rw [t.comm r y,t.assoc,← t.assoc r y r,t.comm r y,t.assoc y r r,eq,m]
    rw [t.comm]
    exact le_antisymm o (l.left.ge.trans (t.mono i.le (i.trans w).le))
  exact v.not_ge (le_sSup (s:=S) z')

theorem iter_anti {T : Op} (t : Tri T) {z b : U} : Antitone (iterT T b z) :=
  antitone_nat_of_succ_le fun _ => t.snd _ _

theorem iter_low {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) {n m : ℕ} (i : n < m) (q : a < iterT T b z n) :
    iterT T b z m < iterT T b z n :=
  (iter_anti t (Nat.succ_le_iff.mpr i)).trans_lt (h.decrease t c q k.2)

theorem iter_pos_limit {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) {N : ℕ} {u : U} (l : a < u)
    (w : iterT T b z N = u) (v : T u u = a) (d : ∀ y, u < y → y ≤ b → a < T u y)
    (n : ℕ) : a < iterT T b z n ↔ n < N * 2 := by
  have r (m : ℕ) (p : m < N) : u < iterT T b z m := by
    have i := l.trans_le (w.ge.trans (iter_anti t p.le))
    exact w.symm.trans_lt (iter_low h t c k p i)
  constructor
  · intro e
    refine lt_of_not_ge fun g => e.not_ge ((iter_anti t g).trans_eq ?_)
    rw [mul_two,iterT_add h t c k.1,w,v]
  intro e
  rcases lt_or_ge n N with i|i
  · exact l.trans (r _ i)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le i
  rw [iterT_add h t c k.1,w]
  exact d _ (r m (by omega)) (iterT_box h t k.1 _).2

def beforeCut (i j : PairN) : Prop :=
  beforeN i j ∨ 2^(i.1+j.1)*2 ≤ i.2*2^j.1

theorem trunc_scale {T : Op} {a b : U} (v₀ : Falls T a b) (t : Tri T) (c : Cont T) :
    ∃ f : PairN → U, Scale T a b f beforeCut := by
  have h := v₀.1
  obtain ⟨x,⟨i,j⟩,xz,xm⟩ := zero_root v₀ t c
  obtain ⟨g,g0,m,q,e⟩ := h.roots t c x i j
  let f : PairN → U := fun i => iterT T b (g i.1) i.2
  have d (n k r : ℕ) : iterT T b (g n) k = iterT T b (g (n+r)) (k*2^r) := by
    induction r with
    | zero => rw [pow_zero,mul_one,Nat.add_zero]
    | succ r v =>
      rw [v,pow_succ,← mul_assoc,← Nat.add_assoc]
      exact iterT_twice t (q _) _
  have cut (n : ℕ) : iterT T b (g n) (2^n) = x := by
    have z := d 0 1 n
    rw [Nat.zero_add,one_mul,g0] at z
    rw [← z]
    change T x b = x
    rw [t.comm,idem_mul t c h.right,min_eq_right j.le]
  refine ⟨f,fun i => iterT_box h t (m _).1 _,?_,?_,?_⟩
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change iterT T b (g n) k ≤ iterT T b (g r) w ↔ _
    rw [d n k r,d r w n,Nat.add_comm r n]
    change _ ↔ w * 2^n ≤ k * 2^r ∨ 2^(n+r)*2 ≤ k * 2^r
    have o := iter_pos_limit h t c (m (n+r)) i (cut (n+r)) xz xm
    constructor
    · intro l
      rcases le_or_gt (w*2^n) (k*2^r) with s|s
      · exact Or.inl s
      exact Or.inr (le_of_not_gt fun m' =>
        (iter_low h t c (m (n+r)) s ((o _).mpr m')).not_ge l)
    rintro (s|s)
    · exact iter_anti t s
    exact (le_of_not_gt (mt (o _).mp s.not_gt)).trans (iterT_box h t (m _).1 _).1
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change T (iterT T b (g n) k) (iterT T b (g r) w) = _
    rw [d n k r,d r w n,Nat.add_comm r n,← iterT_add h t c (m _).1]
    rfl
  intro x y l v w
  have p : x < T (⨆ n, g n) y := by
    rw [e,idem_mul t c h.right,min_eq_right w];exact v
  rw [lc_sup t c.left] at p
  obtain ⟨n,k⟩ := lt_iSup_iff.mp p
  obtain ⟨u,i⟩ := iInf_lt_iff.mp ((iterT_limit h t c (m n)).trans_lt (l.trans_lt v))
  have j : ∃ r, iterT T b (g n) r < y := ⟨u,i⟩
  have r := Nat.find_spec j
  obtain ⟨o,s⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find j ≠ 0 from by
    intro z;rw [z] at r;exact w.not_gt r)
  have a' := le_of_not_gt (Nat.find_min j (show o < Nat.find j by rw [s];exact Nat.lt_succ_self _))
  rw [s] at r
  exact ⟨(n,o+1),k.trans_le (t.mono le_rfl a'),r⟩

def LukaOn (T : Op) (a b : U) :=
  ∃ f : U → U, StrictMono f ∧ range f = Icc a b ∧ ∀ x y, T (f x) (f y) = f (luka x y)

noncomputable def midU : U := ⟨1/2,by norm_num,by norm_num⟩

theorem luka_falls : Falls luka ⊥ ⊤ := by
  refine ⟨⟨luka_tri.zero _,luka_tri.one _,bot_lt_top,fun x k j e => ?_⟩,midU,
    ⟨show (0:ℝ) < 1/2 by norm_num,show (1:ℝ)/2 < 1 by norm_num⟩,?_⟩
  · have a : max 0 (x.val+x.val-1) = x.val := congrArg Subtype.val e
    exact (max_lt (show 0 < x.val from k)
      (show x.val+x.val-1 < x.val by linarith [show x.val < 1 from j])).ne a
  apply Subtype.ext
  norm_num [luka_val,midU]

theorem luka_rep {T : Op} {a b : U} (h : Falls T a b) (t : Tri T) (c : Cont T) :
    LukaOn T a b := by
  obtain ⟨f,p⟩ := trunc_scale luka_falls luka_tri luka_cont
  obtain ⟨g,q⟩ := trunc_scale h t c
  refine ⟨extendS a f g,fun _ _ k => extend_lt p q bot_le k le_top,?_,fun x y =>
    le_antisymm (extend_mul_le luka_tri (t.law c) p q x y) ?_⟩
  · refine Set.Subset.antisymm ?_ fun x k => ⟨_,extend_inv q p k⟩
    rintro _ ⟨x,rfl⟩
    exact extend_mem q x
  have w := extend_mul_le t (luka_tri.law luka_cont) q p (extendS a f g x) (extendS a f g y)
  rw [extend_inv p q (show x ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩),
    extend_inv p q (show y ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩)] at w
  have k : T (extendS a f g x) (extendS a f g y) ∈ Icc a b :=
    ⟨h.1.left.ge.trans (t.mono (extend_mem q x).1 (extend_mem q y).1),
      (t.fst _ _).trans (extend_mem q x).2⟩
  exact (extend_mono w).trans_eq (extend_inv q p k)

theorem luka_boost {T : Op} (t : Law T) {a b x : U} (h : LukaOn T a b)
    (i : x ∈ Ioo a b) : a < res T x a := by
  obtain ⟨f,k,w,v⟩ := h
  have z : f ⊥ = a := by
    have l : a ≤ f ⊥ := (show f ⊥ ∈ Icc a b by rw [← w];exact mem_range_self _).1
    obtain ⟨r,rfl⟩ := show a ∈ range f by rw [w];exact ⟨le_rfl,(i.1.trans i.2).le⟩
    exact le_antisymm (k.monotone bot_le) l
  obtain ⟨p,rfl⟩ := show x ∈ range f by rw [w];exact ⟨i.1.le,i.2.le⟩
  have u : p < ⊤ := lt_of_le_of_ne le_top (by
    rintro rfl
    obtain ⟨r,e⟩ := show b ∈ range f by rw [w];exact ⟨(i.1.trans i.2).le,le_rfl⟩
    exact i.2.not_ge (e.ge.trans (k.monotone le_top)))
  have n : ⊥ < negU p := show 0 < 1-p.val by exact sub_pos.mpr u
  have q : luka p (negU p) = ⊥ := by
    apply Subtype.ext
    change max 0 (p.val+(1-p.val)-1) = (0:ℝ)
    rw [show p.val+(1-p.val)-1=0 by ring,max_self]
  exact (z.symm.trans_lt (k n)).trans_le (t.gc.mpr (by rw [v,q,z]))

theorem idem_below_res {T : Op} (t : Law T) (c : Cont T) {p x y : U}
    (k : IdemT T p) (i : p ≤ x) (j : y < p) : res T x y = y := by
  have z : T p (res T x y) ≤ y := (t.mono i le_rfl).trans (t.mulres x y)
  rw [idem_mul t.toTri c k] at z
  exact le_antisymm ((min_le_iff.mp z).resolve_left j.not_ge) (t.right x y)

noncomputable def Law.q {P : Op} (l : Law P) : Quan U :=
  ⟨P,⊤,res P,l.unit,l.comm,l.assoc,l.gc.symm⟩

def ArchT (P : Op) : Prop := ∀ x, IdemT P x → x = ⊥ ∨ x = ⊤

variable {P : Op}

theorem idem_between (t : Tri P) (c : Cont P) {x p y : U}
    (i : IdemT P p) (u : x ≤ p) (v : p ≤ y) : P x y = min x y := by
  rw [min_eq_left (u.trans v)]
  exact le_antisymm (t.fst _ _) (by
    rw [t.comm]
    exact le_trans (by rw [idem_mul t c i,min_eq_right u]) (t.mono v le_rfl))

def claim_10 : Prop :=
  ∀ (p : Op), Tri p → Cont p → ∀ x e y, IdemT p e → x ≤ e → e ≤ y → p x y = min x y

theorem prove_claim_10 : claim_10 := fun _ t c _ _ _ i u v => idem_between t c i u v

theorem block_models (t : Tri P) (c : Cont P) {a b : U} (h : Block P a b) :
    LukaOn P a b ∨ ProductOn P a b := by
  by_cases k : Rigid P a b
  · exact Or.inr (product_rep k t c)
  exact Or.inl (luka_rep (falls_of_not_rigid h t k) t c)

def claim_11 : Prop :=
  ∀ (p : Op), Tri p → Cont p → ∀ x, ¬ IdemT p x →
    ∃ a b, a < x ∧ x < b ∧ Block p a b ∧ (LukaOn p a b ∨ ProductOn p a b)

theorem prove_claim_11 : claim_11 := by
  intro p t c x k
  obtain ⟨i,j⟩ := non_id t c k
  have b := non_block t c k
  exact ⟨_,_,i,j,b,block_models t c b⟩

theorem fix_mono (t : Tri P) (c : Cont P) : Monotone (fixAt P) :=
  fun _ _ h => fix_id t c (fix_idem t c _) (h.trans (le_fix t c _))

theorem fixed_eq (t : Tri P) (c : Cont P) {x : U} (h : IdemT P x) : fixAt P x = x :=
  le_antisymm (fix_le h) (le_fix t c x)

theorem div_eq (l : Law P) (c : Cont P) {x y : U} (h : y ≤ x) : P x (res P x y) = y := by
  obtain ⟨v,w⟩ := divide l.toTri c h
  exact le_antisymm (l.mulres _ _) (w.ge.trans (l.mono le_rfl (l.gc.mpr w.le)))

theorem low_anti (l : Law P) {p : U → U} (h : LowerQ l.q (res P) p) : Antitone p := by
  intro x y e
  have r : P (p y) (res P x y) ≤ p x := h x y
  rwa [l.rtop.mpr e,l.one] at r

theorem upper_mono (l : Law P) {p : U → U} (h : UpperQ l.q (res P) p) : Monotone p := by
  intro x y e
  have r : P (p x) (res P x y) ≤ p y := h x y
  rwa [l.rtop.mpr e,l.one] at r

theorem flat_zero (l : Law P) {p : U → U} (h : FlatQ l.q (res P) p) : p ⊥ = ⊤ :=
  top_unique (h.inh.trans (iSup_le fun _ => low_anti l h.low bot_le))

theorem flat_bound (l : Law P) {p : U → U} (h : LowerQ l.q (res P) p) (x : U) :
    p x ≤ res P x (p ⊤) := by
  have r : P (p x) (res P ⊤ x) ≤ p ⊤ := h _ _
  rw [l.rt] at r
  exact l.adj.mpr r

theorem flat_peak (l : Law P) (c : Cont P) {p : U → U} (h : FlatQ l.q (res P) p) :
    fixAt P (p ⊤) ≤ p (p ⊤) := by
  let a := p ⊤
  have u : UpperQ l.q (res P) id := fun x y => l.mulres _ _
  have g : pairing l.q p id = a := by
    have j := pair_l l.q.ord h.low ⊤
    rw [show l.q.r ⊤ = id from funext l.rt] at j
    exact j
  have s : pairing l.q p (fun _ => a) = a := by
    apply le_antisymm (iSup_le fun _ => l.snd _ _)
    exact le_trans (by change a ≤ P (p ⊥) a; rw [flat_zero l h,l.unit]) (pair_at l.q p (fun _ => a) ⊥)
  have z := h.flat u (const_up rfl (res P) a)
  rw [g,s,inf_idem] at z
  apply fix_le
  refine le_antisymm (l.snd _ _) (z.ge.trans (iSup_le fun x => ?_))
  change P (p x) (min x a) ≤ P (p a) a
  rcases le_total x a with w|w
  · rw [min_eq_left w]
    have r : P (p x) (res P a x) ≤ p a := h.low a x
    apply le_trans _ (l.mono r le_rfl)
    rw [l.assoc,l.comm _ a,div_eq l c w]
  · rw [min_eq_right w]
    exact l.mono (low_anti l h.low w) le_rfl

theorem flat_atleast (l : Law P) (c : Cont P) {p : U → U} (h : FlatQ l.q (res P) p)
    {x : U} (u : x ≤ p ⊤) : fixAt P x ≤ p x :=
  (fix_mono l.toTri c u).trans ((flat_peak l c h).trans (low_anti l h.low u))

theorem flat_cap (l : Law P) (c : Cont P) {p : U → U} (h : FlatQ l.q (res P) p)
    {x : U} (u : x ≤ p ⊤) (z : U) : min (fixAt P x) (res P z x) ≤ p z := by
  rw [← idem_mul l.toTri c (fix_idem l.toTri c x)]
  exact (l.mono (flat_atleast l c h u) le_rfl).trans (h.low z x)

noncomputable def dIdeal (P : Op) (x z : U) : U :=
  max (res P z ⊥) (min (fixAt P x) (res P z x))

theorem d_zero (l : Law P) (c : Cont P) : dIdeal P ⊥ = yo (res P) ⊥ := by
  funext z
  rw [dIdeal,fixed_eq l.toTri c (show IdemT P ⊥ from l.zero _),min_eq_left bot_le,
    max_eq_left bot_le]
  rfl

theorem d_origin (l : Law P) (x : U) : dIdeal P x ⊥ = ⊤ :=
  top_unique ((l.rs _).ge.trans (le_max_left _ _))

theorem d_pos (l : Law P) (c : Cont P) {x z : U} (i : ⊥ < x) (j : ⊥ < z) :
    dIdeal P x z = min (fixAt P x) (res P z x) := by
  have w : ⊥ < fixAt P x := i.trans_le (le_fix l.toTri c x)
  refine max_eq_right (le_min (le_of_not_gt fun a => ?_) (l.rmono le_rfl bot_le))
  have u := (l.mono le_rfl a.le).trans (l.mulres z ⊥)
  rw [l.comm,idem_mul l.toTri c (fix_idem l.toTri c _)] at u
  exact (lt_min w j).not_ge u

theorem d_top (l : Law P) (c : Cont P) (x : U) : dIdeal P x ⊤ = x := by
  rw [dIdeal,l.rt,l.rt,min_eq_right (le_fix l.toTri c x),max_eq_right bot_le]

theorem d_self (l : Law P) (c : Cont P) {x : U} (i : ⊥ < x) :
    dIdeal P x x = fixAt P x := by
  rw [d_pos l c i i,l.rs,min_eq_left le_top]

theorem d_least (l : Law P) (c : Cont P) {p : U → U} (h : FlatQ l.q (res P) p)
    {x : U} (u : x ≤ p ⊤) : dIdeal P x ≤ p := by
  intro z
  apply max_le _ (flat_cap l c h u z)
  have a : P (p ⊥) (res P z ⊥) ≤ p z := h.low _ _
  rwa [flat_zero l h,l.unit] at a

theorem d_low (l : Law P) (x : U) : LowerQ l.q (res P) (dIdeal P x) := by
  intro a b
  change P (max _ _) (res P a b) ≤ max _ _
  rcases le_total (min (fixAt P x) (res P b x)) (res P b ⊥) with u|u
  · rw [max_eq_left u]
    exact ((l.q.ord.lower ⊥ a b)).trans (le_max_left _ _)
  rw [max_eq_right u]
  exact le_trans (le_min ((l.fst _ _).trans (min_le_left _ _))
    ((l.mono (min_le_right _ _) le_rfl).trans (l.q.ord.lower x a b))) (le_max_right _ _)

theorem d_pair (l : Law P) (c : Cont P) {u : U → U} (h : UpperQ l.q (res P) u) (x : U) :
    pairing l.q (dIdeal P x) u = max (u ⊥) (min (fixAt P x) (u x)) := by
  apply le_antisymm
  · refine iSup_le fun z => ?_
    change P (dIdeal P x z) (u z) ≤ _
    rw [dIdeal]
    rcases le_total (min (fixAt P x) (res P z x)) (res P z ⊥) with a|a
    · rw [max_eq_left a,l.comm]
      exact (h _ _).trans (le_max_left _ _)
    rw [max_eq_right a]
    exact le_trans (le_min ((l.fst _ _).trans (min_le_left _ _))
      (by rw [l.comm]; exact (l.mono le_rfl (min_le_right _ _)).trans (h z x))) (le_max_right _ _)
  · apply max_le
    · apply le_trans _ (pair_at l.q (dIdeal P x) u ⊥)
      change _ ≤ P (dIdeal P x ⊥) (u ⊥)
      rw [d_origin l,l.unit]
    · apply le_trans _ (pair_at l.q (dIdeal P x) u x)
      rw [← idem_mul l.toTri c (fix_idem l.toTri c x)]
      exact l.mono (le_trans (by rw [l.rs,min_eq_left le_top]) (le_max_right _ (min (fixAt P x) (res P x x)))) le_rfl

theorem clip_meet {a b c d k : U} (h : a ≤ c) (j : b ≤ d) :
    max (min a b) (min k (min c d)) = min (max a (min k c)) (max b (min k d)) := by
  apply eq_of_forall_le_iff
  intro t
  have f : t ≤ a → t ≤ c := fun v => v.trans h
  have g : t ≤ b → t ≤ d := fun v => v.trans j
  simp only [le_max_iff,le_min_iff]
  tauto

theorem d_flat (l : Law P) (c : Cont P) (x : U) : FlatQ l.q (res P) (dIdeal P x) := by
  refine ⟨d_low l x,(d_origin l x).ge.trans (le_iSup _ ⊥),?_⟩
  intro u v a b
  rw [d_pair l c (up_inf a b),d_pair l c a,d_pair l c b]
  change max (min (u ⊥) (v ⊥)) (min (fixAt P x) (min (u x) (v x))) =
    min (max (u ⊥) (min (fixAt P x) (u x))) (max (v ⊥) (min (fixAt P x) (v x)))
  have g := upper_mono l a (bot_le : (⊥ : U) ≤ x)
  have f := upper_mono l b (bot_le : (⊥ : U) ≤ x)
  exact clip_meet g f

theorem d_sup (l : Law P) (c : Cont P) (x : U) : QS l.q (res P) (dIdeal P x) x := by
  have a := val_at l.q (d_low l x)
  change QS l.q (res P) (dIdeal P x) (dIdeal P x ⊤) at a
  rwa [d_top l c x] at a

theorem ff_at (l : Law P) {p : U → U} {a : U} (h : FlatQ l.q (res P) p)
    (s : QS l.q (res P) p a) : a = p ⊤ :=
  s.unique l.q.ord l.q.sep (val_at l.q h.low)

theorem d_iff (l : Law P) (c : Cont P) :
    FDomain l.q (res P) ↔ QFun (res P) (incQ l.q) (dIdeal P) := by
  constructor
  · intro f
    obtain ⟨w,h⟩ := approx_iff.mp f
    have eq : dIdeal P = w := by
      funext x
      apply le_antisymm (d_least l c (h.ideal x) (ff_at l (h.ideal x) (h.sup x)).le)
      apply (inc_one (K := l.q)).mp
      rw [h.adj x _ _ (d_flat l c x) (d_sup l c x)]
      exact l.q.ord.id _
    rw [eq]
    exact fun _ _ => (h.full _ _).ge
  · intro f
    refine ⟨l.q.ord,l.q.sep,fun p _ => ⟨_,val_sup l.q p⟩,
      fun x => ⟨dIdeal P x,d_flat l c x,?_⟩⟩
    intro p a h s
    rw [ff_at l h s]
    apply le_antisymm
    · have t := inc_at l.q (dIdeal P x) p ⊤
      rw [d_top l c x] at t
      exact l.gc.mpr t
    exact (f x (p ⊤)).trans (inc_iff.mpr fun i =>
      (inc_at l.q _ _ _).trans (d_least l c h le_rfl i))

theorem id_res (l : Law P) (c : Cont P) (b : ProductBlocks P) {x a : U}
    (i : IdemT P a) (v : ⊥ < a) (u : a < x) : res P x a ≤ a := by
  by_cases m : IdemT P x
  · exact (idem_below_res l c m le_rfl u).le
  have e := floor_spec l.toTri c x
  rcases (le_floor i u.le).eq_or_lt with r|r
  · have z := b x m (v.trans_eq r)
    rw [← r] at z
    have q : res P x a < fixAt P x := by
      refine lt_of_not_ge fun h => u.not_ge ?_
      exact (fix_mul l.toTri c _).ge.trans ((l.mono h le_rfl).trans (l.adj.mp le_rfl))
    exact le_of_not_gt fun h =>
      (product_nz z (u.trans_le (le_fix l.toTri c x))
        ⟨u,le_fix l.toTri c x⟩ ⟨h,q.le⟩).not_ge (l.mulres _ _)
  exact (idem_below_res l c e.1 e.2 r).le

theorem d_cov (l : Law P) (c : Cont P) (b : ProductBlocks P) :
    QFun (res P) (incQ l.q) (dIdeal P) := by
  intro x y
  apply inc_iff.mpr
  intro z
  change P (dIdeal P x z) (res P x y) ≤ dIdeal P y z
  have r : dIdeal P x z ≤ res P z x :=
    max_le (l.rmono le_rfl bot_le) (min_le_right _ _)
  have a : P (dIdeal P x z) (res P x y) ≤ res P z y :=
    (l.mono r le_rfl).trans (l.q.tr _ _ _)
  rcases eq_or_ne y ⊥ with v|v
  · subst y
    rw [d_zero l c]
    exact a
  rcases eq_or_ne z ⊥ with k|k
  · subst z
    rw [d_origin l y]
    exact le_top
  rw [d_pos l c (bot_lt_iff_ne_bot.mpr v) (bot_lt_iff_ne_bot.mpr k)]
  refine le_min ?_ a
  by_cases w : x ≤ fixAt P y
  · have m := fix_id l.toTri c (fix_idem l.toTri c _) w
    rcases eq_or_ne x ⊥ with i|i
    · subst x
      rw [d_zero l c]
      apply le_trans (l.fst _ _)
      have q := d_pos l c (bot_lt_iff_ne_bot.mpr v) (bot_lt_iff_ne_bot.mpr k)
      have z0 : res P z ⊥ ≤ dIdeal P y z := le_max_left _ _
      exact (z0.trans_eq q).trans (min_le_left _ _)
    rw [d_pos l c (bot_lt_iff_ne_bot.mpr i) (bot_lt_iff_ne_bot.mpr k)]
    exact (l.fst _ _).trans ((min_le_left _ _).trans m)
  apply le_trans (l.snd _ _)
  exact (l.rmono le_rfl (le_fix l.toTri c y)).trans (id_res l c b (fix_idem l.toTri c _)
    ((bot_lt_iff_ne_bot.mpr v).trans_le (le_fix l.toTri c _)) (lt_of_not_ge w))

theorem d_need (l : Law P) (c : Cont P) (h : QFun (res P) (incQ l.q) (dIdeal P)) :
    ProductBlocks P := by
  intro x n v
  have i := (non_id l.toTri c n).1
  have z := inc_iff.mp (h x (floorT P x)) x
  change P (dIdeal P x x) (res P x (floorT P x)) ≤ dIdeal P (floorT P x) x at z
  rw [d_self l c (v.trans i), d_pos l c v (v.trans i),
    fixed_eq l.toTri c (floor_spec l.toTri c x).1,idem_mul l.toTri c (fix_idem l.toTri c _)] at z
  have bound := (min_le_iff.mp (z.trans (min_le_left _ _))).resolve_left
    (i.trans_le (le_fix l.toTri c x)).not_ge
  have b := non_block l.toTri c n
  rcases block_models l.toTri c b with a|a
  · exact False.elim ((luka_boost l a (non_id l.toTri c n)).not_ge bound)
  exact a

def claim_12 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), FDomain (t.law c).q (res p) ↔ ProductBlocks p

theorem prove_claim_12 : claim_12 := by
  intro p t c
  exact (d_iff (t.law c) c).trans ⟨d_need _ c,d_cov _ c⟩

theorem arch_fix (l : Law P) (c : Cont P) (h : ArchT P) {a : U} (i : ⊥ < a) :
    fixAt P a = ⊤ :=
  (h _ (fix_idem l.toTri c _)).resolve_left (i.trans_le (le_fix l.toTri c _)).ne'

theorem arch_flat (l : Law P) (c : Cont P) (h : ArchT P) (p : U → U) :
    FlatQ l.q (res P) p ↔ ∃ a, p = yo (res P) a := by
  constructor
  · intro v
    have z : p (p ⊤) = ⊤ := by
      rcases eq_or_ne (p ⊤) ⊥ with w|w
      · rw [w,flat_zero l v]
      exact top_unique ((arch_fix l c h (bot_lt_iff_ne_bot.mpr w)).ge.trans (flat_peak l c v))
    refine ⟨p ⊤,funext fun x => le_antisymm (flat_bound l v.low x) ?_⟩
    have u : P (p (p ⊤)) (res P x (p ⊤)) ≤ p x := v.low _ _
    rw [z,l.unit] at u
    exact u
  · rintro ⟨a,rfl⟩
    exact FlatQ.rep l.q.ord _

def claim_13 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), ArchT p → ∀ f,
    FlatQ (t.law c).q (res p) f ↔ ∃ a, f = yo (res p) a

theorem prove_claim_13 : claim_13 := fun _ t c => arch_flat (t.law c) c

theorem flat_idem (l : Law P) (c : Cont P) {p : U → U} (h : FlatQ l.q (res P) p)
    {x : U} (i : IdemT P x) (a : x ≤ p x) : IdemT P (p x) := by
  have u := h.flat (const_up rfl (res P) (p x)) (l.q.ord.upper x)
  have z : pairing l.q p (fun _ => p x) = p x := by
    apply le_antisymm (iSup_le fun _ => l.snd _ _)
    exact le_trans (by change p x ≤ P (p ⊥) (p x); rw [flat_zero l h,l.unit])
      (pair_at l.q p (fun _ => p x) ⊥)
  rw [z,pair_l l.q.ord h.low,inf_idem] at u
  refine le_antisymm (l.fst _ _) (u.ge.trans (iSup_le fun y => ?_))
  change P (p y) (min (p x) (res P x y)) ≤ P (p x) (p x)
  rcases lt_or_ge y x with j|j
  · rw [idem_below_res l c i le_rfl j]
    exact (l.snd _ _).trans ((min_le_right _ _).trans
      (j.le.trans (i.ge.trans (l.mono a a))))
  exact l.mono (low_anti l h.low j) (min_le_left _ _)

def claim_14 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) f, FlatQ (t.law c).q (res p) f →
    ∀ x, IdemT p x → x ≤ f x → IdemT p (f x)

theorem prove_claim_14 : claim_14 := fun _ t c _ h _ => flat_idem (t.law c) c h

noncomputable def segQ (l : Law P) (c : Cont P) {a b : U} [Fact (a ≤ b)]
    (i : IdemT P a) (j : IdemT P b) : Quan (↥(Icc a b)) where
  m := fun x y => ⟨P x.val y.val,i.ge.trans (l.mono x.property.1 y.property.1),
    (l.fst _ _).trans x.property.2⟩
  e := ⊤
  r := fun x y => ⟨min b (res P x.val y.val),
    le_min (x.property.1.trans x.property.2) (y.property.1.trans (l.right _ _)), min_le_left _ _⟩
  unit := fun x => Subtype.ext ((idem_mul l.toTri c j).trans (min_eq_right x.property.2))
  com := fun _ _ => Subtype.ext (l.comm _ _)
  asc := fun _ _ _ => Subtype.ext (l.assoc _ _ _)
  adj := by
    intro x y z
    change P x.val y.val ≤ z.val ↔ y.val ≤ min b (res P x.val z.val)
    rw [le_min_iff,← l.gc]
    exact (and_iff_right y.property.2).symm

theorem restrict_flat (l : Law P) (c : Cont P) {p : U → U} (h : FlatQ l.q (res P) p)
    {x : U} (n : ¬ IdemT P x) (v : x ≤ p ⊤) :
    letI : Fact (floorT P x ≤ fixAt P x) := ⟨(non_block l.toTri c n).lt.le⟩
    let k := segQ l c (floor_spec l.toTri c x).1 (show IdemT P (fixAt P x) from fix_idem l.toTri c _)
    ∃ ρ : Icc (floorT P x) (fixAt P x) → Icc (floorT P x) (fixAt P x),
      (∀ z, (ρ z).val = min (fixAt P x) (p z.val)) ∧ FlatQ k k.r ρ := by
  let a := floorT P x
  let b := fixAt P x
  have m := non_block l.toTri c n
  let _ : Fact (a ≤ b) := ⟨m.lt.le⟩
  let k := segQ l c m.left m.right
  let s : Icc a b := ⟨min b (p ⊤),le_min m.lt.le ((floor_spec l.toTri c x).2.trans v),min_le_left _ _⟩
  refine ⟨yo k.r s,fun z => ?_,FlatQ.rep k.ord s⟩
  change min b (res P z.val (min b (p ⊤))) = min b (p z.val)
  rcases le_total b (p ⊤) with w|w
  · rw [min_eq_left w,l.rtop.mpr z.property.2,min_eq_left le_top,
      min_eq_left (w.trans (low_anti l h.low le_top))]
  rw [min_eq_right w]
  exact le_antisymm (le_min (min_le_left _ _)
    ((min_le_min_right _ (fix_mono l.toTri c v)).trans (flat_cap l c h le_rfl _)))
    (min_le_min_left _ (flat_bound l h.low _))

def claim_15 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) f, FlatQ (t.law c).q (res p) f →
    ∀ x (n : ¬ IdemT p x), x ≤ f ⊤ →
    letI : Fact (floorT p x ≤ fixAt p x) := ⟨(non_block t c n).lt.le⟩
    let k := segQ (t.law c) c (floor_spec t c x).1 (show IdemT p (fixAt p x) from fix_idem t c _)
    ∃ ρ : Icc (floorT p x) (fixAt p x) → Icc (floorT p x) (fixAt p x),
      (∀ z, (ρ z).val = min (fixAt p x) (f z.val)) ∧ FlatQ k k.r ρ

theorem prove_claim_15 : claim_15 :=
  fun _ t c _ h _ n v => restrict_flat (t.law c) c h n v

def claim_16 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p),
    (∀ z, dIdeal p ⊥ z = res p z ⊥) ∧ (∀ x, ⊥ < x → dIdeal p x ⊥ = ⊤) ∧
    (∀ x z, ⊥ < x → ⊥ < z → dIdeal p x z = min (fixAt p x) (res p z x)) ∧
    ∀ x, FlatQ (t.law c).q (res p) (dIdeal p x) ∧ QS (t.law c).q (res p) (dIdeal p x) x ∧
      ∀ f a, FlatQ (t.law c).q (res p) f → QS (t.law c).q (res p) f a → x ≤ a → dIdeal p x ≤ f

theorem prove_claim_16 : claim_16 := by
  intro p t c
  let l := t.law c
  exact ⟨fun z => congrFun (d_zero l c) z,fun x _ => d_origin l x,
    fun _ _ i j => d_pos l c i j,
    fun x => ⟨d_flat l c x,d_sup l c x,fun _ _ h s v => d_least l c h (v.trans_eq (ff_at l h s))⟩⟩

def claim_17 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), ProductBlocks p → Sober (SigmaQ (t.law c).q (res p))

theorem prove_claim_17 : claim_17 :=
  fun p t c v => prove_claim_8 _ _ rfl ((prove_claim_12 p t c).mpr v)

theorem scott_char (l : Law P) (c : Cont P) {u : U → U} (h : UpperQ l.q (res P) u) :
    ScottQ l.q (res P) u ↔ ∀ x, ⊥ < x → fixAt P x < u x → u x = u ⊥ := by
  constructor
  · intro s x _ v
    have a := s.2 _ _ (d_flat l c x) (d_sup l c x)
    rw [d_pair l c h] at a
    exact le_antisymm ((le_max_iff.mp a).resolve_right (not_le_of_gt
      ((min_le_left _ _).trans_lt v))) (upper_mono l h bot_le)
  · refine fun g => ⟨h,fun p a v b => ?_⟩
    apply le_trans _ (pair_mono (K := l.q) (d_least l c v (ff_at l v b).le) le_rfl)
    rw [d_pair l c h]
    rcases eq_or_ne a ⊥ with j|j
    · subst a
      exact le_max_left _ _
    rcases le_or_gt (u a) (fixAt P a) with i|i
    · exact le_max_of_le_right (le_min i le_rfl)
    exact le_max_of_le_left (g a (bot_lt_iff_ne_bot.mpr j) i).le

def Sier (k : Quan Q) : QTop k Q where
  isO := fun p => ∀ t : QTop k Q, t.isO id → t.isO p
  high := fun _ _ => QTop.high _
  meet := fun u v t h => t.meet (u t h) (v t h)
  join := fun p f t h => t.join p (fun i => f i t h)
  scal := fun _ {_} u t h => t.scal _ (u t h)

def upperSpace (k : Quan Q) (D : X → X → Q) : QTop k X where
  isO := UpperQ k D
  high := up_top k D
  meet := up_inf
  join := up_sup
  scal := fun _ {_} g => up_scale g _

theorem sier_id (k : Quan Q) : (Sier k).isO id := fun _ e => e

theorem sier_up (k : Quan Q) {u : Q → Q} (h : (Sier k).isO u) : UpperQ k k.r u :=
  h (upperSpace k k.r) (fun _ _ => k.ev _ _)

theorem sier_spec (k : Quan Q) : omegaQ (Sier k) = k.r := by
  funext x y
  refine le_antisymm (iInf_le (fun u : Opens (Sier k) => k.r (u.val x) (u.val y))
    ⟨id,sier_id k⟩) (le_iInf fun u => k.adj.mp ?_)
  exact sier_up k u.property _ _

theorem open_const (e : K.e = ⊤) (T : QTop K X) (b : Q) : T.isO (fun _ => b) := by
  have q : (fun _ : X => b) = (fun x => K.m b ((⊤ : X → Q) x)) := by
    funext _
    change b = K.m b ⊤
    rw [← e,K.one]
  rw [q]
  exact T.scal _ T.high

theorem open_sup {p q : X → Q} (u : T.isO p) (v : T.isO q) : T.isO (p ⊔ q) := by
  let f : Bool → X → Q := fun i => if i then p else q
  have e : p ⊔ q = (fun x => ⨆ i, f i x) := by
    funext x
    exact le_antisymm (sup_le (le_iSup (fun i => f i x) true)
      (le_iSup (fun i => f i x) false)) (iSup_le fun i => by
        cases i
        · exact le_sup_right
        · exact le_sup_left)
  rw [e]
  exact T.join f (fun i => by cases i <;> simp [f,u,v])

theorem top_ext {t s : QTop K X} (h : ∀ u, t.isO u ↔ s.isO u) : t = s := by
  have q : t.isO = s.isO := funext fun u => propext (h u)
  cases t
  cases s
  congr

theorem upper_sup_chain (l : Law P) {p q : U → U}
    (a : UpperQ l.q (res P) p) (b : UpperQ l.q (res P) q) :
    UpperQ l.q (res P) (p ⊔ q) := by
  intro x y
  rcases le_total (p x) (q x) with u|u
  · rw [Pi.sup_apply,sup_eq_right.mpr u]
    exact (b x y).trans le_sup_right
  rw [Pi.sup_apply,sup_eq_left.mpr u]
  exact (a x y).trans le_sup_left

def capSpace (l : Law P) : QTop l.q U where
  isO := fun u => ∀ x, u x ≤ max (u ⊥) x
  high := fun _ => le_max_left _ _
  meet := by
    intro u v a b x
    change min (u x) (v x) ≤ max (min (u ⊥) (v ⊥)) x
    have := a x
    have := b x
    grind
  join := fun f h x => iSup_le fun i =>
    (h i x).trans (max_le_max (le_iSup (fun j => f j ⊥) i) le_rfl)
  scal := by
    intro r u h x
    change P r (u x) ≤ max (P r (u ⊥)) x
    rcases le_max_iff.mp (h x) with a|a
    · exact (l.mono le_rfl a).trans (le_max_left _ _)
    exact (l.snd _ _).trans (a.trans (le_max_right _ _))

theorem sier_cap (l : Law P) {u : U → U} (h : (Sier l.q).isO u) (x : U) :
    u x ≤ max (u ⊥) x := h (capSpace l) (fun _ => le_max_right _ _) x

noncomputable def lamp (P : Op) (z x : U) : U :=
  min (max (res P z (floorT P z)) (res P z x)) (fixAt P z)

theorem lamp_open (l : Law P) (c : Cont P) {z : U} (_n : ¬ IdemT P z) :
    ScottQ l.q (res P) (lamp P z) := by
  have u : UpperQ l.q (res P) (lamp P z) :=
    up_inf (upper_sup_chain l (const_up rfl _ (res P z (floorT P z)))
      (l.q.ord.upper z)) (const_up rfl _ (fixAt P z))
  apply (scott_char l c u).mpr
  intro x _ h
  have a : fixAt P x < fixAt P z := h.trans_le (min_le_right _ _)
  have b : fixAt P x < z := lt_of_not_ge fun r => a.not_ge
    (fix_id l.toTri c (fix_idem l.toTri c _) r)
  have w : x ≤ floorT P z :=
    (le_fix l.toTri c x).trans (le_floor (fix_idem l.toTri c _) b.le)
  rw [lamp,lamp,max_eq_left (l.rmono le_rfl w),max_eq_left (l.rmono le_rfl bot_le)]

theorem lamp_out (l : Law P) (c : Cont P) {z : U} (n : ¬ IdemT P z) :
    ¬ (Sier l.q).isO (lamp P z) := by
  intro h
  obtain ⟨i,j⟩ := non_id l.toTri c n
  have v : res P z (floorT P z) < fixAt P z := lt_of_not_ge fun g =>
    i.not_ge ((fix_mul l.toTri c z).ge.trans ((l.mono g le_rfl).trans (l.adj.mp le_rfl)))
  have a := sier_cap l h z
  rw [lamp,lamp,l.rs,max_eq_right le_top,min_eq_right le_top,
      max_eq_left (l.rmono le_rfl bot_le),min_eq_left v.le] at a
  exact (max_lt v j).not_ge a

theorem canonical_id_scott (k : Quan Q) : ScottQ k k.r id := by
  refine ⟨fun x y => k.ev _ _,fun p a _ s => ?_⟩
  exact (s.unique k.ord k.sep (val_sup k p)).le

theorem sier_sub (k : Quan Q) {u : Q → Q} (h : (Sier k).isO u) :
    ScottQ k k.r u := h (SigmaQ k k.r) (canonical_id_scott k)

theorem min_sier (l : Law P) (c : Cont P) (g : P = min) :
    Sier l.q = SigmaQ l.q (res P) := by
  subst P
  refine top_ext fun u => ⟨sier_sub _,fun h => ?_⟩
  have s : ScottQ l.q (res min) u := h
  have v : u = (fun _ => u ⊥) ⊔ (id ⊓ (fun _ => u ⊤)) := by
    funext x
    change u x = max (u ⊥) (min x (u ⊤))
    apply le_antisymm
    · rcases eq_or_ne x ⊥ with j|j
      · subst x
        exact le_max_left _ _
      rcases lt_or_ge x (u x) with a|a
      · have b := (scott_char l c s.1).mp s x (bot_lt_iff_ne_bot.mpr j)
          (by rw [fixed_eq l.toTri c (show IdemT min x from min_self x)]; exact a)
        exact b.le.trans (le_max_left _ _)
      exact le_max_of_le_right (le_min a (upper_mono l s.1 le_top))
    · have w : min (u ⊤) (res min ⊤ x) ≤ u x := s.1 _ _
      rw [l.rt,min_comm] at w
      exact max_le (upper_mono l s.1 bot_le) w
  rw [v]
  exact open_sup (open_const rfl _ _) ((Sier l.q).meet (sier_id _) (open_const rfl _ _))

def claim_18 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), let k := (t.law c).q
    Sier k = SigmaQ k (omegaQ (Sier k)) ↔ p = min

theorem prove_claim_18 : claim_18 := by
  intro p t c
  let l := t.law c
  change Sier l.q = SigmaQ l.q (omegaQ (Sier l.q)) ↔ _
  rw [sier_spec]
  refine ⟨fun h => ?_,min_sier l c⟩
  have v : ∀ x, IdemT p x := by
    intro x
    by_contra n
    exact lamp_out l c n (by rw [h]; exact lamp_open l c n)
  exact funext fun _ => funext fun _ => idem_mul t c (v _)

def claim_19 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) u, UpperQ (t.law c).q (res p) u →
    (ScottQ (t.law c).q (res p) u ↔ ∀ x, ⊥ < x → fixAt p x < u x → u x = u ⊥)

theorem prove_claim_19 : claim_19 := fun _ t c _ u => scott_char (t.law c) c u

theorem right_lower {p : X → Q} : UpperQ K (flip D) p ↔ LowerQ K D p :=
  ⟨fun u x y => u y x, fun u x y => u y x⟩

theorem right_upper {p : X → Q} : LowerQ K (flip D) p ↔ UpperQ K D p :=
  ⟨fun u x y => u y x, fun u x y => u y x⟩

theorem right_val (l : Law P) (c : Cont P) {u : U → U} (h : UpperQ l.q (flip (res P)) u)
    {x : U} (a : u x ≤ floorT P x) : u x = u ⊤ := by
  have q := right_lower.mp h
  refine le_antisymm ?_ (low_anti l q le_top)
  have w := (floor_spec l.toTri c x)
  have s : P (u x) (res P ⊤ x) ≤ u ⊤ := q _ _
  rw [l.rt,l.comm] at s
  exact le_trans (by rw [idem_mul l.toTri c w.1,min_eq_right a])
    ((l.mono w.2 le_rfl).trans s)

theorem right_bound (l : Law P) {u : U → U} (h : UpperQ l.q (flip (res P)) u)
    {x : U} (i : IdemT P x) (g : x ≤ u x) : x ≤ u ⊤ := by
  have s : P (u x) (res P ⊤ x) ≤ u ⊤ := (right_lower.mp h) _ _
  rw [l.rt] at s
  exact i.ge.trans ((l.mono g le_rfl).trans s)

def claim_20 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) u, UpperQ (t.law c).q (flip (res p)) u →
    ∀ x, (u x ≤ floorT p x → u x = u ⊤) ∧ (IdemT p x → x ≤ u x → x ≤ u ⊤)

theorem prove_claim_20 : claim_20 :=
  fun _ t c _ h _ => ⟨right_val (t.law c) c h,right_bound (t.law c) h⟩

noncomputable def rightSup (P : Op) (p : U → U) : U := ⨅ x, res P (p x) x

theorem right_qs (l : Law P) (p : U → U) : QS l.q (flip (res P)) p (rightSup P p) := by
  intro y
  change l.q.r y (⨅ x, l.q.r (p x) x) = ⨅ x, l.q.r (p x) (l.q.r y x)
  rw [l.q.inf]
  exact iInf_congr fun _ => l.switch _ _ _

noncomputable def roofQ (b : U) (x : U) : U := max b x

theorem roof_pair (l : Law P) (c : Cont P) {b : U} (i : IdemT P b) {u : U → U}
    (h : UpperQ l.q (flip (res P)) u) :
    pairing l.q (roofQ b) u = max (u ⊤) (min b (u ⊥)) := by
  have a := right_lower.mp h
  apply le_antisymm
  · refine iSup_le fun x => ?_
    change P (max b x) (u x) ≤ _
    rcases le_total b x with w|w
    · rw [max_eq_right w]
      exact (l.gc.mp (flat_bound l a x)).trans (le_max_left _ _)
    rw [max_eq_left w, idem_mul l.toTri c i]
    exact le_max_of_le_right (min_le_min le_rfl (low_anti l a bot_le))
  · apply max_le
    · apply le_trans _ (pair_at _ _ _ ⊤)
      change _ ≤ P (max b ⊤) (u ⊤)
      rw [max_eq_right le_top,l.unit]
    apply le_trans _ (pair_at _ _ _ ⊥)
    change _ ≤ P (max b ⊥) (u ⊥)
    rw [max_eq_left bot_le,idem_mul l.toTri c i]

theorem roof_flat (l : Law P) (c : Cont P) {b : U} (i : IdemT P b) :
    FlatQ l.q (flip (res P)) (roofQ b) := by
  refine ⟨right_upper.mpr (upper_sup_chain l (const_up rfl _ b)
    (show UpperQ l.q (res P) id from fun _ _ => l.mulres _ _)),
    le_trans (le_max_right _ _) (le_iSup (roofQ b) ⊤),?_⟩
  intro u v h j
  rw [roof_pair l c i (up_inf h j),roof_pair l c i h,roof_pair l c i j]
  change max (min (u ⊤) (v ⊤)) (min b (min (u ⊥) (v ⊥))) =
    min (max (u ⊤) (min b (u ⊥))) (max (v ⊤) (min b (v ⊥)))
  have g := low_anti l (right_lower.mp h) (bot_le : (⊥ : U) ≤ ⊤)
  have f := low_anti l (right_lower.mp j) (bot_le : (⊥ : U) ≤ ⊤)
  exact clip_meet g f

theorem roof_qs (l : Law P) (c : Cont P) {b : U} (i : IdemT P b) (v : ⊥ < b) :
    QS l.q (flip (res P)) (roofQ b) ⊥ := by
  have e : rightSup P (roofQ b) = ⊥ := bot_unique (le_trans (iInf_le _ ⊥)
    (show res P (roofQ b ⊥) ⊥ ≤ ⊥ from (idem_below_res l c i (le_max_left _ _) v).le))
  exact e ▸ right_qs l (roofQ b)

theorem roof_open (l : Law P) (c : Cont P) {b : U} (i : IdemT P b) (v : ⊥ < b) {u : U → U}
    (s : ScottQ l.q (flip (res P)) u) : (∀ x, u x = u ⊤) ∨ ∀ x, u x ≤ b := by
  have j := s.2 _ _ (roof_flat l c i) (roof_qs l c i v)
  rw [roof_pair l c i s.1] at j
  have h := low_anti l (right_lower.mp s.1)
  rcases le_max_iff.mp j with f|f
  · exact Or.inl fun _ => le_antisymm ((h bot_le).trans f) (h le_top)
  exact Or.inr fun _ => (h bot_le).trans (f.trans (min_le_left _ _))

def claim_21 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) b, IdemT p b → ⊥ < b → b < ⊤ →
    ∀ u, ScottQ (t.law c).q (flip (res p)) u → (∀ x, u x = u ⊤) ∨ ∀ x, u x ≤ b

theorem prove_claim_21 : claim_21 :=
  fun _ t c _ i v _ _ h => roof_open (t.law c) c i v h

abbrev AboveQ (x : U) := {w : U // x < w ∨ w = ⊤}

noncomputable def rStep (P : Op) (x t : U) : U :=
  ⨆ w : AboveQ x, res P w.val t

theorem r_pair (l : Law P) (x : U) {u : U → U} (h : UpperQ l.q (flip (res P)) u) :
    pairing l.q (rStep P x) u = ⨆ w : AboveQ x, u w.val := by
  rw [pair_symm]
  exact (pair_sup l.q u (fun w : AboveQ x => res P w.val)).trans
    (iSup_congr fun w => pair_l l.q.ord (right_lower.mp h) w.val)

theorem r_step_flat (l : Law P) (x : U) : FlatQ l.q (flip (res P)) (rStep P x) := by
  refine ⟨right_upper.mpr (up_sup (fun w : AboveQ x => res P w.val)
    (fun w => l.q.ord.upper w.val)),?_,?_⟩
  · exact le_iSup_of_le ⊤ (le_iSup_of_le (⟨⊤,Or.inr rfl⟩ : AboveQ x) (l.rs _).ge)
  intro u v h g
  rw [r_pair l x (up_inf h g),r_pair l x h,r_pair l x g]
  apply le_antisymm (le_inf (iSup_mono fun _ => inf_le_left) (iSup_mono fun _ => inf_le_right))
  rw [iSup_inf_eq]
  apply iSup_le
  intro a
  rw [inf_iSup_eq]
  refine iSup_le fun b => ?_
  rcases le_total a.val b.val with j|j
  · exact le_iSup_of_le a (inf_le_inf le_rfl (low_anti l (right_lower.mp g) j))
  exact le_iSup_of_le b (inf_le_inf (low_anti l (right_lower.mp h) j) le_rfl)

theorem r_inc (l : Law P) (x : U) {p : U → U} (h : LowerQ l.q (flip (res P)) p) :
    incQ l.q (rStep P x) p = ⨅ w : AboveQ x, p w.val := by
  unfold incQ
  change (⨅ t, l.q.r (⨆ w : AboveQ x, res P w.val t) (p t)) = _
  simp_rw [l.q.rs]
  rw [iInf_comm]
  exact iInf_congr fun w => yon l.q.ord.op h w.val

theorem r_top (l : Law P) {p : U → U} (h : FlatQ l.q (flip (res P)) p) : p ⊤ = ⊤ :=
  top_unique (h.inh.trans (iSup_le fun _ => upper_mono l (right_upper.mp h.low) le_top))

theorem r_above (l : Law P) (c : Cont P) (a : ArchT P) {p : U → U}
    (h : FlatQ l.q (flip (res P)) p) {w : U} (i : rightSup P p < w) : p w = ⊤ := by
  obtain ⟨x,g⟩ := iInf_lt_iff.mp i
  have v : x < P (p x) w := lt_of_not_ge fun z => g.not_ge (l.gc.mpr z)
  have j : res P w x < p x := lt_of_not_ge fun z => v.not_ge (l.adj.mp z)
  have e := h.flat (const_up rfl (flip (res P)) (p x)) (l.q.ord.op.upper x)
  have q : pairing l.q p (fun _ => p x) = p x := by
    refine le_antisymm (iSup_le fun _ => l.snd _ _) (le_trans ?_ (pair_at _ _ _ ⊤))
    change p x ≤ P (p ⊤) (p x)
    rw [r_top l h,l.unit]
  rw [q,pair_l l.q.ord.op h.low,inf_idem] at e
  have b : p x ≤ max (P (p w) (p x)) (res P w x) := by
    refine e.ge.trans (iSup_le fun y => ?_)
    change P (p y) (min (p x) (res P y x)) ≤ _
    rcases le_total y w with u|u
    · exact le_max_of_le_left (l.mono (upper_mono l (right_upper.mp h.low) u) (min_le_left _ _))
    exact le_max_of_le_right ((l.snd _ _).trans ((min_le_right _ _).trans (l.rmono u le_rfl)))
  have t := (le_max_iff.mp b).resolve_right j.not_ge
  exact top_unique ((arch_fix l c a (bot_lt_of_lt j)).ge.trans
    (fix_le (le_antisymm (l.snd _ _) t)))

theorem r_strict (l : Law P) (c : Cont P) (a : ArchT P) {p : U → U}
    (h : FlatQ l.q (flip (res P)) p) {w x : U} (j : x < w) :
    res P (rightSup P p) x ≤ p w := by
  let s := rightSup P p
  let z := res P s x
  rcases eq_or_ne s ⊤ with i|i
  · change res P s x ≤ _
    rw [i,l.rt]
    have f : P (p ⊤) (res P ⊤ w) ≤ p w := (right_upper.mp h.low) ⊤ w
    rw [r_top l h,l.unit,l.rt] at f
    exact j.le.trans f
  have := nhdsGT_neBot_of_exists_gt (a := s) ⟨⊤,lt_top_iff_ne_top.mpr i⟩
  have g : Continuous (fun y => P y z) := c.comp (continuous_id.prodMk continuous_const)
  have u : P s z < w := (l.mulres _ _).trans_lt j
  obtain ⟨y,ys,hy⟩ := (eventually_mem_nhdsWithin.and
    (g.continuousWithinAt.tendsto.eventually (eventually_lt_nhds u) :
      ∀ᶠ y in 𝓝[>] s, P y z < w)).exists
  have f : P (p y) (res P y w) ≤ p w := (right_upper.mp h.low) y w
  rw [r_above l c a h ys,l.unit] at f
  exact (l.gc.mpr hy.le).trans f

theorem r_adj (l : Law P) (c : Cont P) (a : ArchT P) (x : U) {p : U → U}
    (h : FlatQ l.q (flip (res P)) p) :
    incQ l.q (rStep P x) p = res P (rightSup P p) x := by
  rw [r_inc l x h.low]
  apply le_antisymm
  · rw [l.gc]
    by_contra! v
    obtain ⟨w,i,j⟩ := exists_between v
    have u : rightSup P p ≤ res P (p w) w := iInf_le _ w
    exact j.not_ge ((l.mono le_rfl (iInf_le (fun z : AboveQ x => p z.val) ⟨w,Or.inl i⟩)).trans
      (l.adj.mp u))
  apply le_iInf
  rintro ⟨w,i|i⟩
  · exact r_strict l c a h i
  change _ ≤ p w
  rw [i,r_top l h]
  exact le_top

theorem r_domain (l : Law P) (c : Cont P) (a : ArchT P) :
    FDomain l.q (flip (res P)) := by
  have s : QSep l.q (flip (res P)) := fun u v => l.q.sep v u
  refine ⟨l.q.ord.op,s,fun p _ => ⟨_,right_qs l p⟩,fun x => ⟨_,r_step_flat l x,?_⟩⟩
  intro p y h j
  rw [j.unique l.q.ord.op s (right_qs l p)]
  exact r_adj l c a x h

theorem r_sober_arch (l : Law P) (c : Cont P) (h : Sober (SigmaQ l.q (flip (res P)))) :
    ArchT P := by
  intro b i
  by_contra! v
  have u := bot_lt_iff_ne_bot.mpr v.1
  obtain ⟨x,j,k⟩ := exists_between (lt_top_iff_ne_top.mpr v.2)
  obtain ⟨p,e⟩ := (sep_iff _).mpr ((sober_iff _).mp h).1 x ⊤ k.ne
  rcases roof_open l c i u (show ScottQ l.q (flip (res P)) p.val from p.property) with w|w
  · exact e (w _)
  exact e (right_val l c (show ScottQ l.q (flip (res P)) p.val from p.property).1
    ((w x).trans (le_floor i j.le)))

def claim_22 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), let k := (t.law c).q
    (FDomain k (flip (res p)) ↔ Sober (SigmaQ k (flip (res p)))) ∧
    (Sober (SigmaQ k (flip (res p))) ↔ ArchT p) ∧ (ArchT p ↔ FDomain k (flip (res p)))

theorem prove_claim_22 : claim_22 := by
  intro p t c
  let l := t.law c
  have x := prove_claim_8 l.q (flip (res p)) rfl
  have y := r_sober_arch l c
  have z := r_domain l c
  exact ⟨⟨x,z ∘ y⟩,⟨y,x ∘ z⟩,⟨z,y ∘ x⟩⟩

theorem pr_arch : ArchT prodU := by
  intro x i
  by_contra! h
  exact prod_block.gap _ (bot_lt_iff_ne_bot.mpr h.1) (lt_top_iff_ne_top.mpr h.2) i

theorem pr_origin : rStep prodU ⊥ ⊥ = ⊥ := by
  apply bot_unique
  apply iSup_le
  rintro ⟨w,h⟩
  have a : ⊥ < w := h.elim id (fun e => e ▸ bot_lt_top)
  change res prodU w ⊥ ≤ ⊥
  have e : res prodU w ⊥ = ⊥ := by
    apply Subtype.ext
    rw [prod_res,ite_eq_right a.not_ge]
    exact zero_div _
  exact e.le

theorem step_pos (l : Law P) {x : U} (h : ⊥ < x) : rStep P ⊥ x = ⊤ :=
  top_unique (le_iSup_of_le (⟨x,Or.inl h⟩ : AboveQ ⊥) (l.rs _).ge)

theorem pr_norep : ¬ ∃ a, rStep prodU ⊥ = yo (flip (res prodU)) a := by
  rintro ⟨a,h⟩
  let l := prod_tri.law prod_cont
  rcases eq_or_ne a ⊥ with w|w
  · subst a
    exact bot_ne_top (pr_origin.symm.trans ((congrFun h ⊥).trans (l.rs _)))
  obtain ⟨x,u,v⟩ := exists_between (bot_lt_iff_ne_bot.mpr w)
  exact v.not_ge (l.rtop.mp ((congrFun h x).symm.trans (step_pos l u)))

def claim_23 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), ArchT p → ∀ u,
    FlatQ (t.law c).q (flip (res p)) u ↔ ∃ a, u = yo (flip (res p)) a

theorem refute_claim_23 : ¬ claim_23 :=
  fun h => pr_norep ((h _ prod_tri prod_cont pr_arch _).mp
    (r_step_flat (prod_tri.law prod_cont) ⊥))

def claim_24 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), let k := (t.law c).q
    ArchT p → ∀ x, FlatQ k (flip (res p)) (rStep p x) ∧
      ∀ f, FlatQ k (flip (res p)) f →
       QS k (flip (res p)) f (rightSup p f) ∧
       incQ k (rStep p x) f = res p (rightSup p f) x

theorem prove_claim_24 : claim_24 :=
  fun _ t c h x => ⟨r_step_flat (t.law c) x,
    fun _ v => ⟨right_qs (t.law c) _,r_adj (t.law c) c h _ v⟩⟩

def claim_25 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) f, FlatQ (t.law c).q (res p) f →
    ∀ x, ¬ IdemT p x → x ≤ f ⊤ → f ⊤ = x

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  let l := prod_tri.law prod_cont
  have a : (⊥ : U) < midU := show (0:ℝ) < 1/2 by norm_num
  have b : midU < (⊤ : U) := show (1:ℝ)/2 < 1 by norm_num
  have e : yo (res prodU) ⊤ ⊤ = ⊤ := l.rs _
  exact b.ne (h prodU prod_tri prod_cont _ (FlatQ.rep l.q.ord ⊤) _
    (prod_block.gap _ a b) (b.le.trans_eq e.symm) |>.symm.trans e)

def claim_26 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), ∀ x,
    ¬ IdemT p x → ScottQ (t.law c).q (res p) (lamp p x) ∧
      ¬ (Sier (t.law c).q).isO (lamp p x)

theorem prove_claim_26 : claim_26 :=
  fun _ t c _ n => ⟨lamp_open (t.law c) c n,lamp_out (t.law c) c n⟩

def claim_27 : Prop :=
  ∀ (p : Op), Tri p → Cont p → ∀ x a b : U,
    IdemT p a → x < a → a ≤ b → res p b x = x

theorem prove_claim_27 : claim_27 :=
  fun _ t c _ _ _ i x y => idem_below_res (t.law c) c i y x

def claim_28 : Prop :=
  ∀ (p : Op), Tri p → Cont p → ∀ (a b : U) (u : a < b), IdemT p a → IdemT p b →
    let _ : Fact (a ≤ b) := ⟨u.le⟩
    ∃ q : Quan (↥(Icc a b)), q.e = ⊤ ∧ ∀ x y,
      (q.m x y).val = p x.val y.val ∧ (q.r x y).val = min b (res p x.val y.val)

theorem prove_claim_28 : claim_28 := by
  intro p t c a b u i j
  let _ : Fact (a ≤ b) := ⟨u.le⟩
  exact ⟨segQ (t.law c) c i j,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

def claim_29 : Prop :=
  ∀ (p : Op), Tri p → Cont p → ArchT p → LukaOn p ⊥ ⊤ ∨ ProductOn p ⊥ ⊤

theorem prove_claim_29 : claim_29 := fun _ t c a => block_models t c
  ⟨t.zero _,t.one _,bot_lt_top,fun _ x y i => (a _ i).elim x.ne' y.ne⟩

def agreeQ (T : QTop K X) (p q : Pt T.mod) : QTop K X where
  isO := fun v => ∃ u : Opens T, u.val = v ∧ p.val u = q.val u
  high := ⟨_,T.topval,p.property.2.1.trans q.property.2.1.symm⟩
  meet := by
    rintro _ _ ⟨u,rfl,a⟩ ⟨v,rfl,b⟩
    exact ⟨_,T.infval u v,by rw [p.property.2.2,q.property.2.2,a,b]⟩
  join := by
    intro I f h
    choose u hu hv using h
    refine ⟨T.mod.join u,funext fun x => iSup_congr fun i => congrFun (hu i) x,?_⟩
    rw [p.property.1.1,q.property.1.1,show p.val ∘ u = q.val ∘ u from funext hv]
  scal := by
    rintro r _ ⟨u,rfl,a⟩
    exact ⟨T.mod.act r u,rfl,by rw [p.property.1.2,q.property.1.2,a]⟩

def coindQ (T : QTop K X) (f : X → Y) : QTop K Y where
  isO := fun u => T.isO (u ∘ f)
  high := T.high
  meet := fun a b => T.meet a b
  join := fun u h => T.join (fun i => u i ∘ f) h
  scal := fun r {_} a => T.scal r a

theorem sier_cont (T : QTop K X) (f : X → Q) : ContQ T (Sier K) f ↔ T.isO f :=
  ⟨fun g => g _ (sier_id _), fun h _ u => u (coindQ T f) h⟩

theorem sier_sober (k : Quan Q) : Sober (Sier k) := by
  intro p
  let u : Opens (Sier k) := ⟨id,sier_id k⟩
  let a := p.val u
  let t := agreeQ (Sier k) p ((Sier k).eta a)
  have e : t.isO id := ⟨u,rfl,rfl⟩
  refine ⟨a,fun v => ?_,fun _ g => (g u).symm⟩
  obtain ⟨w,h,g⟩ := v.property t e
  have z : w = v := Subtype.ext h
  exact z ▸ g

def claim_30 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), omegaQ (Sier k) = k.r ∧ Sober (Sier k)

theorem prove_claim_30 : claim_30 := fun _ => ⟨sier_spec _,sier_sober _⟩

def claim_31 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U) (s : QTop k V)
    (i : U → V), Function.Injective i → ContQ t s i →
    (∀ u, t.isO u → ∃ v, s.isO v ∧ v ∘ i = u) →
    ∀ f, ContQ t (Sier k) f → ∃ g, ContQ s (Sier k) g ∧ g ∘ i = f

theorem prove_claim_31 : claim_31 := by
  intro R U V _ k t s i _ _ m f h
  obtain ⟨g,j,v⟩ := m f ((sier_cont t f).mp h)
  exact ⟨g,(sier_cont s g).mpr j,v⟩

def QFrameLaw (k : Quan Q) : Prop := ∀ a b, k.m a b = a ⊓ b

def DistQ (Q : Type) [CompleteLattice Q] : Prop :=
  ∀ {I : Type} (a : Q) (u : I → Q), a ⊓ (⨆ i, u i) = ⨆ i, a ⊓ u i

def ShapeQ (k : Quan Q) (u : Q → Q) : Prop :=
  ∃ r a b, ∀ x, u x = (a ⊔ k.m x r) ⊓ b

noncomputable def threeF : U := ⟨3/4,by norm_num,by norm_num⟩

noncomputable def counterS (x : U) : U := max (min x midU) (prodU threeF x)

theorem scounter : (Sier (prod_tri.law prod_cont).q).isO counterS := by
  let L := (prod_tri.law prod_cont).q
  exact open_sup ((Sier L).meet (sier_id _) (open_const rfl _ midU))
    ((Sier L).scal threeF (sier_id _))

theorem scounter_out : ¬ ShapeQ (prod_tri.law prod_cont).q counterS := by
  rintro ⟨r,a,b,h⟩
  have f (x : U) : max (min x.val (1/2)) ((3/4)*x.val) =
      min (max a.val (x.val*r.val)) b.val := congrArg Subtype.val (h x)
  have u := f ⊥
  have v := f ⊤
  have m := f midU
  have j := f threeF
  norm_num [midU,threeF] at u v m j
  have ar := a.property.1
  have rt := r.property.2
  have r0 := r.property.1
  have w : (3:ℝ)/4 ≤ b.val := by
    have q := v.le.trans (min_le_right _ _)
    linarith
  have e : a.val = 0 := by
    have q := (min_le_iff.mp u.ge).resolve_right (by linarith)
    exact le_antisymm (le_trans (le_max_left _ _) q) ar
  rw [e,max_eq_right (by positivity)] at m j
  have g : 1 ≤ r.val := by
    have q := m.le.trans (min_le_left _ _)
    linarith
  have z : r.val = 1 := le_antisymm rt g
  rw [z,mul_one,min_eq_left (by linarith)] at j
  norm_num at j

def claim_32 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), k.e = ⊤ → DistQ R →
    (∀ r a b, k.m (a ⊓ b) r = k.m a r ⊓ k.m b r) →
    ∀ u, (Sier k).isO u ↔ ShapeQ k u

theorem refute_claim_32 : ¬ claim_32 := by
  intro h
  let l := prod_tri.law prod_cont
  have a : ∀ r x y, prodU (x ⊓ y) r = prodU x r ⊓ prodU y r := by
    intro r x y
    rcases le_total x y with j|j
    · rw [inf_eq_left.mpr j,inf_eq_left.mpr (l.mono j le_rfl)]
    rw [inf_eq_right.mpr j,inf_eq_right.mpr (l.mono j le_rfl)]
  exact scounter_out ((h l.q rfl (fun _ _ => inf_iSup_eq _ _) a _).mp scounter)

def claim_33 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), k.e = ⊤ →
    ∀ u, ShapeQ k u → (Sier k).isO u

theorem prove_claim_33 : claim_33 := by
  rintro R _ k e u ⟨r,a,b,h⟩
  have q : u = ((fun _ => a) ⊔ (fun x => k.m r x)) ⊓ (fun _ => b) :=
    funext fun x => by rw [h,k.com]; rfl
  rw [q]
  exact (Sier k).meet (open_sup (open_const e _ _) ((Sier k).scal r (sier_id _))) (open_const e _ _)

def claim_34 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (p : U → R),
    PrintedFlat k d p ↔ (⊤ : R) = ⊥

theorem prove_claim_34 : claim_34 := by
  intro R U _ k d p
  refine ⟨PrintedFlat.trivial,fun e => ?_⟩
  have all : ∀ x y : R, x ≤ y := fun _ _ => le_top.trans (e.le.trans bot_le)
  exact ⟨fun _ _ => all _ _,all _ _,fun _ _ _ _ => le_antisymm (all _ _) (all _ _)⟩

def claim_35 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), QOrd k d → ∀ x,
    PrintedFlat k d (yo d x)

theorem refute_claim_35 : ¬ claim_35 :=
  fun h => top_ne_bot (h min_law.q _ min_law.q.ord ⊥).trivial

def LiteralDomain (k : Quan Q) (D : X → X → Q) : Prop :=
  QOrd k D ∧ QSep k D ∧ (∀ p, PrintedFlat k D p → ∃ a, QS k D p a) ∧
    ∀ x, ∃ u, PrintedFlat k D u ∧ ∀ p a, PrintedFlat k D p → QS k D p a → incQ k u p = D x a

def LiteralScott (k : Quan Q) (D : X → X → Q) (u : X → Q) : Prop :=
  UpperQ k D u ∧ ∀ p a, PrintedFlat k D p → QS k D p a → u a ≤ pairing k p u

theorem no_literal (l : Law P) (d : U → U → U) : ¬ LiteralDomain l.q d := by
  intro h
  obtain ⟨_,a,_⟩ := h.2.2.2 ⊥
  exact top_ne_bot a.trivial

theorem literal_open (l : Law P) (d : U → U → U) (u : U → U) :
    LiteralScott l.q d u ↔ UpperQ l.q d u :=
  ⟨And.left,fun h => ⟨h,fun _ _ e _ => False.elim (top_ne_bot e.trivial)⟩⟩

def claim_36 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), let k := (t.law c).q
   (LiteralDomain k (res p) ↔ ProductBlocks p) ∧
   (LiteralDomain k (flip (res p)) ↔ ArchT p)

theorem refute_claim_36 : ¬ claim_36 := by
  intro h
  have a := h prodU prod_tri prod_cont
  exact no_literal _ _ (a.2.mpr pr_arch)

def claim_37 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), let k := (t.law c).q
    (¬ LiteralDomain k (res p)) ∧ (¬ LiteralDomain k (flip (res p))) ∧
    (∀ u, ¬ PrintedFlat k (res p) u) ∧ (∀ u, ¬ PrintedFlat k (flip (res p)) u) ∧
    (∀ u, LiteralScott k (res p) u ↔ UpperQ k (res p) u) ∧
    ∀ u, LiteralScott k (flip (res p)) u ↔ UpperQ k (flip (res p)) u

theorem prove_claim_37 : claim_37 :=
  fun _ t c => ⟨no_literal (t.law c) _,no_literal (t.law c) _,
    fun _ h => top_ne_bot h.trivial,fun _ h => top_ne_bot h.trivial,
    literal_open _ _,literal_open _ _⟩

theorem mid_pos16 : (⊥ : U) < midU := show (0:ℝ) < 1/2 by norm_num
theorem mid_lt16 : midU < (⊤ : U) := show (1:ℝ)/2 < 1 by norm_num

theorem literal_left_break :
    ∃ u, LiteralScott min_law.q (res min) u ∧ ¬ (Sier min_law.q).isO u ∧
      ∃ x, ⊥ < x ∧ fixAt min x < u x ∧ u x ≠ u ⊥ := by
  let u := res (min : Op) midU
  have a : u midU = ⊤ := min_law.rs _
  have b : u ⊥ = ⊥ := by rw [show u ⊥ = _ from min_res,ite_eq_right mid_pos16.not_ge]
  refine ⟨u,(literal_open min_law _ _).mpr (min_law.q.ord.upper midU),?_,midU,
    mid_pos16,?_,by rw [a,b];exact top_ne_bot⟩
  · intro h
    have q := sier_cap min_law h midU
    rw [a,b,max_eq_right bot_le] at q
    exact mid_lt16.not_ge q
  rw [a,fixed_eq min_tri min_cont (show IdemT min midU from min_self _)]
  exact mid_lt16

def claim_38 : Prop :=
  ∃ u, LiteralScott min_law.q (res min) u ∧ ¬ (Sier min_law.q).isO u ∧
    (∃ x, ⊥ < x ∧ fixAt min x < u x ∧ u x ≠ u ⊥) ∧
    ∃ v, LiteralScott min_law.q (flip (res min)) v ∧ v ⊥ ≠ v ⊤ ∧ midU < v ⊥

theorem prove_claim_38 : claim_38 := by
  obtain ⟨u,a,b,e⟩ := literal_left_break
  refine ⟨u,a,b,e,yo (res min) midU,
    (literal_open min_law _ _).mpr (right_lower.mpr (min_law.q.ord.lower _)),?_,?_⟩
  · change res min ⊥ midU ≠ res min ⊤ midU
    rw [min_law.rtop.mpr bot_le,min_law.rt]
    exact mid_lt16.ne'
  change midU < res min ⊥ midU
  rw [min_law.rtop.mpr bot_le]
  exact mid_lt16

def claim_39 : Prop :=
  ∀ {R : Type} [CompleteLattice R], DistQ R ↔ ∃ k : Quan R, QFrameLaw k

theorem prove_claim_39 : claim_39 := by
  intro R _
  constructor
  · intro h
    let r := fun a b : R => ⨆ z : {z // a ⊓ z ≤ b}, z.val
    have j : ∀ {a b z : R}, a ⊓ z ≤ b ↔ z ≤ r a b := by
      intro a b z
      constructor
      · exact fun v => le_iSup (fun i : {z // a ⊓ z ≤ b} => i.val) ⟨z,v⟩
      intro u
      apply le_trans (inf_le_inf_left a u)
      rw [show r a b = _ from rfl,h]
      exact iSup_le fun x => x.property
    exact ⟨⟨(· ⊓ ·),⊤,r,top_inf_eq,inf_comm,inf_assoc,j⟩,fun _ _ => rfl⟩
  · rintro ⟨k,h⟩ I a p
    simp_rw [← h _ _,k.sup]

def claim_40 : Prop :=
  DistQ U ∧ ¬ QFrameLaw (prod_tri.law prod_cont).q

theorem prove_claim_40 : claim_40 := by
  refine ⟨fun _ _ => inf_iSup_eq _ _,fun h => ?_⟩
  exact prod_block.gap _ mid_pos16 mid_lt16 ((h midU midU).trans (inf_idem _))

def claim_41 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), (∀ x y z, k.m x y ≤ z ↔ y ≤ k.r x z) ∧
    (∀ r : R → R → R, (∀ x y z, k.m x y ≤ z ↔ y ≤ r x z) → r = k.r) ∧
    (∀ {I : Type} x (p : I → R), k.m x (⨆ i, p i) = ⨆ i, k.m x (p i)) ∧
    ∀ {I : Type} x (p : I → R), k.m (⨆ i, p i) x = ⨆ i, k.m (p i) x

theorem prove_claim_41 : claim_41 := by
  intro R _ k
  exact ⟨fun _ _ _ => k.adj,fun _ h => funext fun x => funext fun z =>
    eq_of_forall_le_iff fun y => (h x y z).symm.trans k.adj,k.sup,k.sup'⟩

def claim_42 : Prop :=
  ∀ {R U V H : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R)
    (e : V → V → R) (g : H → H → R), QOrd k d →
    QOrd k (flip d) ∧ QFun d d id ∧
    (∀ f j, QFun d e f → QFun e g j → QFun d g (j ∘ f)) ∧
    (∀ x, k.e ≤ d x x) ∧ ∀ x y z, k.e ≤ d x y → k.e ≤ d y z → k.e ≤ d x z

theorem prove_claim_42 : claim_42 := fun _ _ _ _ d => ⟨d.op,fun _ _ => le_rfl,
    fun _ _ a b x y => (a x y).trans (b _ _),d.id,fun _ _ _ h j => h.trans (d.back j _)⟩

def claim_43 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), QOrd k k.r ∧ QOrd k (flip k.r) ∧ QSep k k.r

theorem prove_claim_43 : claim_43 := fun k => ⟨k.ord,k.ord.op,k.sep⟩

def claim_44 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R), QOrd k (incQ k (X := U)) ∧
    QSep k (incQ k (X := U)) ∧ ∀ [Unique U] (f g : U → R),
      incQ k f g = k.r (f default) (g default)

theorem prove_claim_44 : claim_44 := by
  intro R U _ k
  refine ⟨inc_ord k,fun a b => le_antisymm (inc_one.mp a) (inc_one.mp b),?_⟩
  intro _ f g
  exact le_antisymm (iInf_le _ default) (le_iInf fun i => by rw [Unique.eq_default i])

def claim_45 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) f,
    (LowerQ k d f ↔ QFun (flip d) k.r f) ∧
    (UpperQ k d f ↔ LowerQ k (flip d) f) ∧ (UpperQ k d f ↔ QFun d k.r f)

theorem prove_claim_45 : claim_45 := fun k _ _ => ⟨⟨fun h x y => k.adj.mp (h y x),fun h x y => k.adj.mpr (h y x)⟩,
    right_upper.symm,⟨fun h x y => k.adj.mp (h x y),fun h x y => k.adj.mpr (h x y)⟩⟩

def claim_46 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), QOrd k d →
    (∀ a, LowerQ k d (yo d a)) ∧ (∀ x y, incQ k (yo d x) (yo d y) = d x y) ∧
    (QSep k d ↔ Function.Injective (yo d))

theorem prove_claim_46 : claim_46 := by
  intro R U _ k d h
  refine ⟨h.lower,fun _ y => yon h (h.lower y) _,?_⟩
  constructor
  · intro s x y u
    exact s ((h.id _).trans (congrFun u x).le) ((h.id _).trans (congrFun u y).ge)
  · intro s x y u v
    exact s (funext fun _ => le_antisymm (h.back u _) (h.back v _))

theorem pull_low {f : X → Y} (g : QFun D E f) {u : Y → Q} (p : LowerQ K E u) :
    LowerQ K D (u ∘ f) :=
  fun x y => (K.mono le_rfl (g x y)).trans (p _ _)

theorem push_mono (e : QOrd K E) (f : X → Y) :
    QFun (incQ K) (incQ K) (qPush K E f) := by
  intro p q
  rw [push_inc e _ _ (push_low e _ _)]
  exact inc_iff.mpr fun x => (inc_at K p q x).trans ((K.one _).ge.trans
    (le_iSup_of_le x (K.mono le_rfl (e.id _))))

theorem push_rep (d : QOrd K D) (e : QOrd K E) {f : X → Y} (g : QFun D E f) (x : X) :
    qPush K E f (yo D x) = yo E (f x) := by
  funext y
  refine le_antisymm (iSup_le fun z => ?_) ((K.unit _).ge.trans
    (le_iSup_of_le x (K.mono (d.id _) le_rfl)))
  rw [K.com]
  exact (K.mono le_rfl (g _ _)).trans (e.tr _ _ _)

theorem push_comp (e : QOrd K E) (d : QOrd K F) (f : X → Y) {g : Y → Z}
    (v : QFun E F g) (p : X → Q) :
    qPush K F g (qPush K E f p) = qPush K F (g ∘ f) p := by
  funext z
  exact push_pair e f p (up_pull v (d.upper z))

theorem dual_all_iff (d : QOrd K D) : QAll K D ↔ QAll K (flip D) :=
  ⟨all_dual d,all_dual d.op⟩

def SupMap (k : Quan Q) (D : X → X → Q) (E : Y → Y → Q) (f : X → Y) : Prop :=
  ∀ p a, LowerQ k D p → QS k D p a → QS k E (qPush k E f p) (f a)

theorem left_supmap (e : QOrd K E) {f : X → Y} {g : Y → X} (h : QAdj D E f g) :
    SupMap K D E f := by
  intro p a _ s y
  rw [h,s,push_inc e f p (e.lower y)]
  exact congrArg (incQ K p) (funext fun _ => (h _ _).symm)

theorem supmap_left (d : QOrd K D) (e : QOrd K E) (v : QAll K D) {f : X → Y}
    (g : QFun D E f) (h : SupMap K D E f) : ∃ j, QAdj D E f j := by
  have w := fun y => pull_low g (e.lower y)
  choose b hb using fun y => v _ (w y)
  refine ⟨b,fun x y => le_antisymm ((hb y).ub d x) ?_⟩
  have t : K.e ≤ E (f (b y)) y := by
    rw [h _ _ (w y) (hb y), push_inc e f _ (e.lower y)]
    exact (inc_ord K).id _
  exact (g _ _).trans (e.back t _)

theorem sup_enriched (d : QOrd K D) {p q : X → Q} {a b : X} (u : QS K D p a)
    (v : QS K D q b) : incQ K p q ≤ D a b := by
  rw [u]
  exact inc_iff.mpr fun x => (inc_at _ _ _ _).trans (v.ub d x)

theorem upper_pair_sup (e : QOrd K E) (p : X → Q) (f : X → Y) (u : Y → Q)
    (h : UpperQ K E u) : pairing K (qPush K E f p) u = pairing K p (u ∘ f) :=
  push_pair e _ _ h

def claim_47 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (e : V → V → R),
    QOrd k d → QOrd k e → ∀ f, QFun d e f →
    (∀ p, LowerQ k d p → LowerQ k e (qPush k e f p)) ∧
    (∀ q, LowerQ k e q → LowerQ k d (q ∘ f)) ∧
    (∀ p q, LowerQ k d p → LowerQ k e q → incQ k (qPush k e f p) q = incQ k p (q ∘ f))

theorem prove_claim_47 : claim_47 := fun _ _ _ _ e f a => ⟨fun _ _ => push_low e f _,fun _ => pull_low a,
    fun _ _ _ h => push_inc e f _ h⟩

def claim_48 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R),
    QOrd k d → ∀ p a b, QS k d p a → QS k d p b → k.e ≤ d a b ⊓ d b a

theorem prove_claim_48 : claim_48 := fun _ _ d _ a b h j => le_inf
    ((d.id b).trans ((j b).le.trans (h b).ge)) ((d.id a).trans ((h a).le.trans (j a).ge))

def claim_49 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), QComplete k k.r ∧
    ∀ p, LowerQ k k.r p → QS k k.r p (pairing k p id) ∧ pairing k p id = p k.e

theorem prove_claim_49 : claim_49 := fun k => ⟨qfinish k,fun _ h => ⟨val_sup k _,
    QS.unique k.ord k.sep (val_sup k _) (val_at k h)⟩⟩

def claim_50 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R),
    QOrd k d → (QAll k d ↔ QAll k (flip d))

theorem prove_claim_50 : claim_50 := fun _ _ d => dual_all_iff d

def claim_51 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (e : V → V → R),
    QOrd k d → QOrd k e → QAll k d → QAll k e → ∀ f, QFun d e f →
      ((∃ g, QAdj d e f g) ↔ SupMap k d e f)

theorem prove_claim_51 : claim_51 := fun _ _ _ d e v _ _ h => ⟨fun ⟨_,g⟩ => left_supmap e g,supmap_left d e v h⟩

def claim_52 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R),
    QOrd k d → QAll k d → ∀ r x, ∃ z, QS k d (fun i => k.m r (d i x)) z ∧
      ∀ y, d z y = k.r r (d x y)

theorem prove_claim_52 : claim_52 := by
  intro R U _ k d h c r x
  obtain ⟨z,a⟩ := all_sums h c (fun _ : Unit => r) (fun _ => x)
  have b : ∀ y, d z y = k.r r (d x y) := fun y => by simpa using a y
  refine ⟨z,fun y => ?_,b⟩
  rw [b,show d x y = incQ k (yo d x) (yo d y) from (yon h (h.lower y) x).symm]
  unfold incQ
  rw [k.inf]
  exact iInf_congr fun _ => (k.cur _ _ _).symm

def claim_53 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (e : V → V → R),
    ∀ f g, QAdj d e f g → ∀ r x a, (∀ y, d a y = k.r r (d x y)) →
      ∀ y, e (f a) y = k.r r (e (f x) y)

theorem prove_claim_53 : claim_53 := fun _ _ _ _ _ h _ _ _ b _ => by rw [h,b,h]

def claim_54 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (a : QMod k U) (b : QMod k V) (f : U → V),
   QFun a.rel b.rel f ↔ (∀ x y, a.le x y → b.le (f x) (f y)) ∧
     ∀ r x, b.act r (f x) = f (a.act r x)

theorem refute_claim_54 : ¬ claim_54 := by
  intro h
  let k := min_law.q
  have z := (h k k.self k.self (fun _ => ⊤)).mp (fun _ _ => by
    exact (show _ ≤ k.e from le_top).trans (k.self.ord.id _))
  have a := z.2 ⊥ ⊤
  exact bot_ne_top ((k.bot _).symm.trans a)

def claim_55 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (a : QMod k U) (b : QMod k V) (f : U → V),
   QFun a.rel b.rel f ↔ (∀ x y, a.le x y → b.le (f x) (f y)) ∧
     ∀ r x, b.le (b.act r (f x)) (f (a.act r x))

theorem prove_claim_55 : claim_55 := by
  intro R U V _ k a b f
  constructor
  · intro h
    exact ⟨fun x y g => b.under.mp ((a.under.mpr g).trans (h x y)),
      fun r x => b.res.mp ((a.res.mpr (a.refl _)).trans (h x _))⟩
  · rintro ⟨g,h⟩ x y
    exact b.res.mpr (b.trans (h _ _) (g _ _ (a.res.mp le_rfl)))

def AllowedQ (b : Bool) (k : Quan Q) (D : X → X → Q) (p : X → Q) : Prop :=
  if b then FlatQ k D p else LowerQ k D p

abbrev Pw (b : Bool) (k : Quan Q) (D : X → X → Q) := {p : X → Q // AllowedQ b k D p}

noncomputable def pwRel (b : Bool) (k : Quan Q) (D : X → X → Q) (p q : Pw b k D) : Q :=
  incQ k p.val q.val

theorem pw_ord (b : Bool) (k : Quan Q) (D : X → X → Q) : QOrd k (pwRel b k D) :=
  (inc_ord k).pre Subtype.val

theorem pw_sep (b : Bool) (k : Quan Q) (D : X → X → Q) : QSep k (pwRel b k D) :=
  fun u v => Subtype.ext (le_antisymm (inc_one.mp u) (inc_one.mp v))

variable {bq : Bool}

theorem pw_low (p : Pw bq K D) : LowerQ K D p.val := by
  cases bq
  · exact p.property
  exact (show FlatQ K D p.val from p.property).low

def pwYon (b : Bool) (d : QOrd K D) (a : X) : Pw b K D :=
  ⟨yo D a,by cases b; exact d.lower a; exact FlatQ.rep d a⟩

theorem pw_yo (b : Bool) (d : QOrd K D) (a : X) (p : Pw b K D) :
    pwRel b K D (pwYon b d a) p = p.val a := yon d (pw_low p) a

theorem pw_yfun (b : Bool) (d : QOrd K D) : QFun D (pwRel b K D) (pwYon b d) :=
  fun x y => (pw_yo b d x (pwYon b d y)).ge

theorem pw_img (b : Bool) (e : QOrd K E) {f : X → Y} (v : QFun D E f) (p : Pw b K D) :
    AllowedQ b K E (qPush K E f p.val) := by
  cases b
  · exact push_low e f p.val
  exact FlatQ.image e v p.property

noncomputable def pwMap (b : Bool) (e : QOrd K E) {f : X → Y} (v : QFun D E f) (p : Pw b K D) :
    Pw b K E := ⟨_,pw_img b e v p⟩

theorem pw_mfun (b : Bool) (e : QOrd K E) {f : X → Y} (v : QFun D E f) :
    QFun (pwRel b K D) (pwRel b K E) (pwMap b e v) :=
  fun _ _ => push_mono e f _ _

theorem mix_low {p : X → Q} {w : X → Y → Q} (l : ∀ x, LowerQ K E (w x)) :
    LowerQ K E (mixQ K p w) := by
  intro a r
  unfold mixQ pairing
  rw [K.sup']
  refine iSup_mono fun x => ?_
  rw [K.asc]
  exact K.mono le_rfl (l x _ _)

theorem pw_closed (b : Bool) (p : Pw b K (pwRel b K D)) :
    AllowedQ b K D (mixQ K p.val Subtype.val) := by
  cases b
  · exact mix_low (fun x => pw_low x)
  exact mix_flat (show FlatQ K (pwRel true K D) p.val from p.property)
    (fun x : Pw true K D => (show FlatQ K D x.val from x.property)) (fun _ _ => le_rfl)

noncomputable def pwJoin (b : Bool) (k : Quan Q) (D : X → X → Q) (p : Pw b k (pwRel b k D)) :
    Pw b k D := ⟨_,pw_closed b p⟩

theorem pwJoin_sup (b : Bool) (k : Quan Q) (D : X → X → Q) (p : Pw b k (pwRel b k D)) :
    QS k (pwRel b k D) p.val (pwJoin b k D p) := fun y => mix_inc k p.val Subtype.val y.val

theorem pwJoin_eval (b : Bool) (d : QOrd K D) (p : Pw b K (pwRel b K D)) :
    (pwJoin b K D p).val = p.val ∘ pwYon b d := by
  funext x
  have h := pair_l (pw_ord b K D) (pw_low p) (pwYon b d x)
  rw [show pwRel b K D (pwYon b d x) = (fun q : Pw b K D => q.val x) from
    funext (pw_yo b d x)] at h
  exact h

theorem pw_jfun (b : Bool) (k : Quan Q) (D : X → X → Q) :
    QFun (pwRel b k (pwRel b k D)) (pwRel b k D) (pwJoin b k D) :=
  fun _ _ => sup_enriched (pw_ord b k D) (pwJoin_sup b k D _) (pwJoin_sup b k D _)

theorem pw_join_adj (b : Bool) (k : Quan Q) (D : X → X → Q) :
    QAdj (pwRel b k (pwRel b k D)) (pwRel b k D)
      (pwJoin b k D) (pwYon b (pw_ord b k D)) := pwJoin_sup b k D

theorem pw_second (b : Bool) (d : QOrd K D) :
    QAdj (pwRel b K D) (pwRel b K (pwRel b K D))
      (pwMap b (pw_ord b K D) (pw_yfun b d)) (pwJoin b K D) := by
  intro p q
  change incQ K (qPush K _ _ p.val) q.val = incQ K p.val (pwJoin b K D q).val
  rw [push_inc (pw_ord b K D) (pwYon b d) p.val (pw_low q),pwJoin_eval b d]

theorem pw_domain (d : QOrd K D) : FDomain K (pwRel true K D) := by
  let e := pw_ord true K D
  refine ⟨e,pw_sep _ _ _,fun p h => ⟨_,pwJoin_sup true K D ⟨p,h⟩⟩,fun p => ?_⟩
  let q := pwMap true e (pw_yfun true d) p
  refine ⟨q.val,q.property,fun r a h s => ?_⟩
  rw [s.unique e (pw_sep _ _ _) (pwJoin_sup true K D ⟨r,h⟩)]
  exact pw_second true d p ⟨r,h⟩

theorem QFun.comp {f : X → Y} {g : Y → Z} (v : QFun E F g) (u : QFun D E f) :
    QFun D F (g ∘ f) := fun x y => (u x y).trans (v _ _)

theorem QFun.ident (d : X → X → Q) : QFun d d id := fun _ _ => le_rfl

theorem pw_id (b : Bool) (d : QOrd K D) : pwMap b d (QFun.ident D) = id :=
  funext fun p => Subtype.ext (funext fun x => pair_l d (pw_low p) x)

theorem pw_comp (b : Bool) (e : QOrd K E) (j : QOrd K F) {f : X → Y} {g : Y → Z}
    (u : QFun D E f) (v : QFun E F g) :
    pwMap b j v ∘ pwMap b e u = pwMap b j (v.comp u) :=
  funext fun _ => Subtype.ext (push_comp e j _ v _)

theorem pw_natural (b : Bool) (d : QOrd K D) (e : QOrd K E) {f : X → Y} (u : QFun D E f) :
    pwMap b e u ∘ pwYon b d = pwYon b e ∘ f :=
  funext fun x => Subtype.ext (push_rep d e u x)

theorem pw_unit (b : Bool) (k : Quan Q) (D : X → X → Q) :
    pwJoin b k D ∘ pwYon b (pw_ord b k D) = id :=
  funext fun p => QS.unique (pw_ord b k D) (pw_sep _ _ _)
    (pwJoin_sup b k D _) (QS.rep (pw_ord b k D) p)

theorem pw_yunit (b : Bool) (d : QOrd K D) :
    pwJoin b K D ∘ pwMap b (pw_ord b K D) (pw_yfun b d) = id := by
  funext p
  apply Subtype.ext
  rw [Function.comp_apply,pwJoin_eval b d]
  funext i
  change (⨆ a, K.m (p.val a) (pwRel b K D (pwYon b d i) (pwYon b d a))) = p.val i
  simp_rw [pw_yo]
  exact pair_l d (pw_low p) i

theorem pw_mul_natural (b : Bool) (e : QOrd K E) {f : X → Y} (u : QFun D E f) :
    pwMap b e u ∘ pwJoin b K D = pwJoin b K E ∘ pwMap b (pw_ord b K E) (pw_mfun b e u) := by
  funext p
  apply (pw_ord b K E).ext (pw_sep _ _ _)
  intro q
  change incQ K (qPush K E f (mixQ K p.val Subtype.val)) q.val =
    pwRel b K E (pwJoin b K E _) q
  rw [push_inc e _ _ (pw_low q),mix_inc,pwJoin_sup]
  change _ = incQ K (qPush K _ _ p.val) (yo (pwRel b K E) q)
  rw [push_inc (pw_ord b K E) _ _ ((pw_ord b K E).lower q)]
  exact congrArg (incQ K p.val) (funext fun _ => (push_inc e f _ (pw_low q)).symm)

theorem pw_assoc (b : Bool) (k : Quan Q) (D : X → X → Q) :
    pwJoin b k D ∘ pwJoin b k (pwRel b k D) =
      pwJoin b k D ∘ pwMap b (pw_ord b k D) (pw_jfun b k D) := by
  funext p
  apply (pw_ord b k D).ext (pw_sep _ _ _)
  intro q
  rw [Function.comp_apply,Function.comp_apply,pwJoin_sup,pwJoin_sup]
  change incQ k (mixQ k p.val Subtype.val) _ =
    incQ k (qPush k _ _ p.val) (yo (pwRel b k D) q)
  rw [mix_inc,push_inc (pw_ord b k D) _ _ ((pw_ord b k D).lower q)]
  exact congrArg (incQ k p.val) (funext fun i => (pwJoin_sup b k D i q).symm)

def WeightedAlg (b : Bool) (d : QOrd K D) (s : Pw b K D → X) : Prop :=
  ∃ h : QFun (pwRel b K D) D s, s ∘ pwYon b d = id ∧
    s ∘ pwMap b d h = s ∘ pwJoin b K D

theorem alg_sup (b : Bool) (d : QOrd K D) {s : Pw b K D → X} (a : WeightedAlg b d s) :
    QSep K D ∧ ∀ p, QS K D p.val (s p) := by
  obtain ⟨m,j,_⟩ := a
  have z : ∀ x, s (pwYon b d x) = x := congrFun j
  constructor
  · intro x y i v
    have u : pwYon b d x = pwYon b d y :=
      pw_sep b K D (i.trans (pw_yfun b d _ _)) (v.trans (pw_yfun b d _ _))
    exact (z x).symm.trans ((congrArg s u).trans (z y))
  intro p y
  refine le_antisymm (inc_iff.mpr fun x => ?_) ?_
  · have w : p.val x ≤ D x (s p) := by
      rw [← pw_yo b d]
      exact (m _ _).trans_eq (by rw [z])
    exact (K.mono w le_rfl).trans (d.tr _ _ _)
  exact (m p (pwYon b d y)).trans_eq (by rw [z])

theorem sup_alg (b : Bool) (d : QOrd K D) (r : QSep K D)
    {s : Pw b K D → X} (a : ∀ p, QS K D p.val (s p)) : WeightedAlg b d s := by
  have m : QFun (pwRel b K D) D s := fun p q => sup_enriched d (a p) (a q)
  refine ⟨m,funext fun x => QS.unique d r (a _) (QS.rep d x),?_⟩
  funext p
  apply d.ext r
  intro y
  rw [Function.comp_apply,Function.comp_apply,a,a]
  change incQ K (qPush K D s p.val) (yo D y) = incQ K (mixQ K p.val Subtype.val) _
  rw [push_inc d _ _ (d.lower y),mix_inc]
  exact congrArg (incQ K p.val) (funext fun i => a i y)

def AlgMap (b : Bool) (e : QOrd K E) (s : Pw b K D → X) (t : Pw b K E → Y)
    (f : X → Y) : Prop :=
  ∃ h : QFun D E f, f ∘ s = t ∘ pwMap b e h

theorem plain_alg_map (d : QOrd K D) (e : QOrd K E) {s : Pw false K D → X}
    {t : Pw false K E → Y} (a : WeightedAlg false d s) (j : WeightedAlg false e t) (f : X → Y) :
    AlgMap false e s t f ↔ ∃ g, QAdj D E f g := by
  obtain ⟨u,v⟩ := alg_sup _ _ a
  obtain ⟨x,y⟩ := alg_sup _ _ j
  constructor
  · rintro ⟨h,r⟩
    refine supmap_left d e (fun p hp => ⟨_,v ⟨p,hp⟩⟩) h ?_
    intro p w hp hw
    let i : Pw false K D := ⟨p,hp⟩
    have eq : f (s i) = t (pwMap false e h i) := congrFun r i
    rw [hw.unique d u (v i),eq]
    exact y _
  · rintro ⟨g,h⟩
    refine ⟨((adj_iff d e f g).mp h).1,funext fun p => ?_⟩
    exact QS.unique e x (left_supmap e h _ _ (pw_low p) (v p)) (y _)

theorem alg_universal (b : Bool) (d : QOrd K D) (e : QOrd K E) {s : Pw b K E → Y}
    (a : WeightedAlg b e s) (f : X → Y) (h : QFun D E f) :
    ∃! g, AlgMap b e (pwJoin b K D) s g ∧ g ∘ pwYon b d = f := by
  obtain ⟨m,u,r⟩ := a
  let j := pwMap b e h
  refine ⟨s ∘ j,⟨⟨m.comp (pw_mfun b e h),?_⟩,?_⟩,?_⟩
  · change (s ∘ pwMap b e h) ∘ _ = _
    rw [Function.comp_assoc,pw_mul_natural,← Function.comp_assoc,← r,Function.comp_assoc,pw_comp]
  · rw [Function.comp_assoc,show j = _ from rfl,pw_natural b d e h,← Function.comp_assoc,u]
    rfl
  rintro g ⟨⟨v,w⟩,z⟩
  have l := congrArg (fun a => a ∘ pwMap b (pw_ord b K D) (pw_yfun b d)) w
  change (g ∘ pwJoin b K D) ∘ _ = (s ∘ pwMap b e v) ∘ _ at l
  rw [Function.comp_assoc,pw_yunit,Function.comp_assoc,pw_comp] at l
  subst f
  exact l

theorem pw_complete (k : Quan Q) (D : X → X → Q) : QComplete k (pwRel false k D) :=
  ⟨pw_ord _ _ _,pw_sep _ _ _,fun p h => ⟨_,pwJoin_sup false k D ⟨p,h⟩⟩⟩

theorem free_left (d : QOrd K D) (e : QComplete K E) (f : X → Y) (h : QFun D E f) :
    ∃! g, (∃ j, QAdj (pwRel false K D) E g j) ∧ g ∘ pwYon false d = f := by
  choose s hs using fun p : Pw false K E => e.2.2 p.val (pw_low p)
  have a := sup_alg false e.1 e.2.1 hs
  have l := pw_complete K D
  have j := sup_alg false l.1 l.2.1 (pwJoin_sup false K D)
  simp_rw [← plain_alg_map l.1 e.1 j a]
  exact alg_universal false d e.1 a f h

theorem pw_coc (b : Bool) (d : QOrd K D) :
    (∀ p : Pw b K D, ∃ a, QS K D p.val a) ↔
    ∃ s, QAdj (pwRel b K D) D s (pwYon b d) := by
  constructor
  · intro c
    choose s hs using c
    exact ⟨s,hs⟩
  rintro ⟨s,h⟩
  exact fun p => ⟨s p,h p⟩

theorem pw_alg_iff (b : Bool) (d : QOrd K D) :
    (∃ s, WeightedAlg b d s) ↔ QSep K D ∧ ∀ p : Pw b K D, ∃ a, QS K D p.val a := by
  constructor
  · rintro ⟨s,h⟩
    have a := alg_sup b d h
    exact ⟨a.1,fun _ => ⟨_,a.2 _⟩⟩
  rintro ⟨u,h⟩
  choose s hs using h
  exact ⟨s,sup_alg b d u hs⟩

def claim_56 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (h : QOrd k d),
    (QAll k d ↔ ∃ s, QAdj (pwRel false k d) d s (pwYon false h)) ∧
    (FDc k d ↔ ∃ s, QAdj (pwRel true k d) d s (pwYon true h))

theorem prove_claim_56 : claim_56 := by
  intro R U _ k d h
  rw [← pw_coc,← pw_coc]
  exact ⟨⟨fun v p => v p.val p.property,fun v p a => v ⟨p,a⟩⟩,
    ⟨fun v p => v p.val p.property,fun v p a => v ⟨p,a⟩⟩⟩

def claim_57 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (h : QOrd k d),
    QComplete k (pwRel false k d) ∧
    QAdj (pwRel false k (pwRel false k d)) (pwRel false k d)
      (pwJoin false k d) (pwYon false (pw_ord false k d)) ∧
    ∀ p : Pw false k (pwRel false k d), QS k (pwRel false k d) p.val (pwJoin false k d p) ∧
      (pwJoin false k d p).val = p.val ∘ pwYon false h ∧
      (pwJoin false k d p).val = fun x => ⨆ i, k.m (p.val i) (i.val x)

theorem prove_claim_57 : claim_57 := fun k d h => ⟨pw_complete k d,pw_join_adj _ _ _,fun p =>
    ⟨pwJoin_sup _ _ _ p,pwJoin_eval false h p,rfl⟩⟩

def claim_58 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (e : V → V → R)
    (g : QOrd k d), QComplete k e → ∀ f, QFun d e f →
      ∃! j, (∃ i, QAdj (pwRel false k d) e j i) ∧ j ∘ pwYon false g = f

theorem prove_claim_58 : claim_58 := fun _ _ _ g => free_left g

def claim_59 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (e : V → V → R)
    (v : QOrd k e) (f : U → V) (h : QFun d e f),
    ∃ j, QAdj (pwRel false k d) (pwRel false k e) (pwMap false v h) j

theorem prove_claim_59 : claim_59 := fun _ _ _ v _ h => ⟨fun p => ⟨_,pull_low h (pw_low p)⟩,
    fun _ p => push_inc v _ _ (pw_low p)⟩

def claim_60 : Prop :=
  ∀ {R U V H : Type} [CompleteLattice R] (k : Quan R) (b : Bool) (d : U → U → R)
    (e : V → V → R) (j : H → H → R) (u : QOrd k d) (v : QOrd k e) (w : QOrd k j)
    (f : U → V) (g : V → H) (p : QFun d e f) (q : QFun e j g),
    QFun (pwRel b k d) (pwRel b k e) (pwMap b v p) ∧
    pwMap b u (QFun.ident d) = id ∧ pwMap b w q ∘ pwMap b v p = pwMap b w (q.comp p) ∧
    pwMap b v p ∘ pwYon b u = pwYon b v ∘ f ∧
    pwMap b v p ∘ pwJoin b k d = pwJoin b k e ∘ pwMap b (pw_ord b k e) (pw_mfun b v p)

theorem prove_claim_60 : claim_60 := fun _ b _ _ _ u v w _ _ p q => ⟨pw_mfun b v p,pw_id b u,
    pw_comp b v w p q,pw_natural b u v p,pw_mul_natural b v p⟩

def claim_61 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (b : Bool) (d : U → U → R) (v : QOrd k d),
    QFun d (pwRel b k d) (pwYon b v) ∧
    QFun (pwRel b k (pwRel b k d)) (pwRel b k d) (pwJoin b k d) ∧
    pwJoin b k d ∘ pwYon b (pw_ord b k d) = id ∧
    pwJoin b k d ∘ pwMap b (pw_ord b k d) (pw_yfun b v) = id ∧
    pwJoin b k d ∘ pwJoin b k (pwRel b k d) =
      pwJoin b k d ∘ pwMap b (pw_ord b k d) (pw_jfun b k d)

theorem prove_claim_61 : claim_61 := fun k b d v => ⟨pw_yfun b v,pw_jfun b k d,pw_unit b k d,pw_yunit b v,pw_assoc b k d⟩

def claim_62 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (h : QOrd k d),
    ((∃ s, WeightedAlg false h s) ↔ QSep k d ∧ QAll k d) ∧
    ((∃ s, WeightedAlg true h s) ↔ QSep k d ∧ FDc k d) ∧
    (∀ b s, WeightedAlg b h s ↔ QSep k d ∧ ∀ p, QS k d p.val (s p))

theorem prove_claim_62 : claim_62 := by
  intro R U _ k d h
  rw [pw_alg_iff,pw_alg_iff]
  refine ⟨and_congr_right fun _ => ?_,and_congr_right fun _ => ?_,fun b s =>
    ⟨alg_sup b h,fun v => sup_alg b h v.1 v.2⟩⟩
  · exact ⟨fun v p a => v ⟨p,a⟩,fun v p => v _ p.property⟩
  exact ⟨fun v p a => v ⟨p,a⟩,fun v p => v _ p.property⟩

def claim_63 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (e : V → V → R)
    (u : QOrd k d) (v : QOrd k e) s t, WeightedAlg false u s → WeightedAlg false v t →
    ∀ f, AlgMap false v s t f ↔ ∃ g, QAdj d e f g

theorem prove_claim_63 : claim_63 := fun _ _ _ u v _ _ => plain_alg_map u v

def claim_64 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (h : QOrd k d),
    (∀ x, FlatQ k d (yo d x)) ∧
    (∀ p : Pw true k (pwRel true k d), FlatQ k d (mixQ k p.val Subtype.val)) ∧
    FDomain k (pwRel true k d) ∧
    QAdj (pwRel true k d) (pwRel true k (pwRel true k d))
      (pwMap true (pw_ord true k d) (pw_yfun true h)) (pwJoin true k d) ∧
    QAdj (pwRel true k (pwRel true k d)) (pwRel true k d)
      (pwJoin true k d) (pwYon true (pw_ord true k d)) ∧
    ∀ p : Pw true k (pwRel true k d), QS k (pwRel true k d) p.val (pwJoin true k d p) ∧
      (pwJoin true k d p).val = p.val ∘ pwYon true h ∧
      (pwJoin true k d p).val = fun x => ⨆ i, k.m (p.val i) (i.val x)

theorem prove_claim_64 : claim_64 := fun k d h => ⟨FlatQ.rep h,pw_closed true,pw_domain h,pw_second true h,
   pw_join_adj _ _ _,fun p => ⟨pwJoin_sup true k d p,pwJoin_eval true h p,rfl⟩⟩

theorem below_le {p : X → Q} {z : X} (h : FlatQ K D p) (a : QS K D p z) (i x : X) :
    K.m (belowQ K D i x) (D x z) ≤ p i := by
  rw [K.cut]
  exact le_trans (iInf_le _ (⟨p,h⟩ : IdealsQ K D))
    (iInf_le _ (⟨z,a⟩ : {b // QS K D p b}))

theorem below_prop (d : QOrd K D) (x y : X) : belowQ K D x y ≤ D x y :=
  (K.one _).ge.trans ((K.mono le_rfl (d.id y)).trans
    (below_le (FlatQ.rep d y) (QS.rep d y) x y))

theorem below_low (k : Quan Q) (D : X → X → Q) (y : X) : LowerQ k D (yo (belowQ k D) y) := by
  intro a b
  refine le_iInf fun p => le_iInf fun z => k.cut.mp ?_
  rw [k.flip]
  exact (k.mono (below_le p.property z.property b y) le_rfl).trans (p.property.low _ _)

theorem below_up (d : QOrd K D) (x : X) : UpperQ K D (belowQ K D x) := by
  intro a b
  refine le_iInf fun p => le_iInf fun z => K.cut.mp ?_
  rw [K.asc]
  exact (K.mono le_rfl (d.tr _ _ _)).trans (below_le p.property z.property x a)

theorem below_domain (d : QOrd K D) (s : QSep K D) (c : FDc K D) :
    FDomain K D ↔ ∀ x, FlatQ K D (yo (belowQ K D) x) ∧ QS K D (yo (belowQ K D) x) x := by
  constructor
  · intro h x
    obtain ⟨w,g⟩ := approx_iff.mp h
    rw [show yo (belowQ K D) x = w x from funext fun a => g.below a x]
    exact ⟨g.ideal x,g.sup x⟩
  · intro h
    refine ⟨d,s,c,fun x => ⟨_,(h x).1,fun p a v u => ?_⟩⟩
    exact le_antisymm (sup_enriched d (h x).2 u) (inc_iff.mpr fun i => below_le v u i x)

theorem below_inter (h : FDomain K D) (x y : X) :
    belowQ K D x y = ⨆ z, K.m (belowQ K D z y) (belowQ K D x z) := by
  obtain ⟨w,g⟩ := approx_iff.mp h
  simp_rw [g.below]
  exact (congrFun (g.inter (g.ideal y) (g.sup y)) x).symm

theorem fd_string (d : QOrd K D) (s : QSep K D) :
    FDomain K D ↔ ∃ w m, QAdj D (pwRel true K D) w m ∧
      QAdj (pwRel true K D) D m (pwYon true d) := by
  constructor
  · intro h
    obtain ⟨w,g⟩ := approx_iff.mp h
    choose m v using fun p : Pw true K D => g.dc p.val p.property
    exact ⟨fun x => ⟨w x,g.ideal x⟩,m,fun x p => g.adj _ _ _ p.property (v p),v⟩
  rintro ⟨w,m,i,j⟩
  have a : ∀ p : Pw true K D, QS K D p.val (m p) := j
  refine ⟨d,s,fun p h => ⟨_,a ⟨p,h⟩⟩,fun x => ⟨_,(w x).property,?_⟩⟩
  intro p z u e
  rw [QS.unique d s e (a ⟨p,u⟩)]
  exact i x ⟨p,u⟩

def claim_65 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), QOrd k d →
    ∀ p u, LowerQ k d p → UpperQ k d u →
      (∀ a, pairing k p (d a) = p a ∧ pairing k (yo d a) u = u a) ∧
      QS k k.r (qPush k k.r u p) (pairing k p u) ∧
      (∀ a, QS k d p a → p ≤ yo d a ∧ pairing k p u ≤ u a)

theorem prove_claim_65 : claim_65 := by
  intro R U _ k d h p u v l
  refine ⟨fun _ => ⟨pair_l h v _,pair_u h l _⟩,?_,fun _ j => ⟨j.ub h,pair_bound h j l⟩⟩
  intro y
  rw [eval_sum,push_inc k.ord u p (k.ord.lower y)]
  rfl

def claim_66 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (h : QOrd k d),
   QSep k d → (FDomain k d ↔ ∃ w m, QAdj d (pwRel true k d) w m ∧
     QAdj (pwRel true k d) d m (pwYon true h))

theorem prove_claim_66 : claim_66 := fun _ _ d => fd_string d

def claim_67 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), QOrd k d →
    (∀ x y, belowQ k d x y ≤ d x y) ∧ (∀ z, LowerQ k d (yo (belowQ k d) z)) ∧
    (∀ z, UpperQ k d (belowQ k d z)) ∧
    (FDomain k d → ∀ x y, belowQ k d x y = ⨆ z, k.m (belowQ k d z y) (belowQ k d x z)) ∧
    (QSep k d → FDc k d → (FDomain k d ↔ ∀ x, FlatQ k d (yo (belowQ k d) x) ∧
      QS k d (yo (belowQ k d) x) x)) ∧
    ∀ w, ApproxQ k d w → ∀ x y, belowQ k d x y = w y x

theorem prove_claim_67 : claim_67 :=
  fun k d h => ⟨below_prop h,below_low k d,below_up h,below_inter,below_domain h,
    fun _ j => j.below⟩

theorem QFrameLaw.integral (h : QFrameLaw K) : K.e = ⊤ := by
  have v := K.unit ⊤
  rwa [h _,inf_top_eq] at v

theorem QFrameLaw.dist (h : QFrameLaw K) : DistQ Q := by
  intro I a p
  simp_rw [← h _ _,K.sup]

theorem QFrameLaw.distrib (h : QFrameLaw K) (x y z : Q) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by
  simp_rw [← h x _,(K.gal x).l_sup]

theorem QFrameLaw.four (h : QFrameLaw K) {a b c d : Q} (u : a ≤ c) (v : b ≤ d) (x : Q) :
    (a ⊔ x ⊓ c) ⊓ (b ⊔ x ⊓ d) = (a ⊓ b) ⊔ x ⊓ (c ⊓ d) := by
  have q (p r : Q) (w : p ≤ r) : p ⊔ x ⊓ r = (x ⊔ p) ⊓ r := by
    rw [inf_comm (x ⊔ p),h.distrib,inf_eq_right.mpr w,inf_comm r,sup_comm]
  rw [q a c u,q b d v,q (a ⊓ b) (c ⊓ d) (inf_le_inf u v)]
  have y : (x ⊔ a) ⊓ (x ⊔ b) = x ⊔ (a ⊓ b) := by
    rw [h.distrib,inf_eq_right.mpr le_sup_left,inf_comm _ b,h.distrib,inf_comm b a,
      ← sup_assoc,sup_eq_left.mpr (show b ⊓ x ≤ x from inf_le_right)]
  rw [← y]
  ac_rfl

theorem frame_directed (d : QOrd K D) (g : QFrameLaw K) {p : X → Q} (v : LowerQ K D p) :
    FlatQ K D p ↔ K.e ≤ ⨆ x, p x ∧
      ∀ x y, p x ⊓ p y = ⨆ z, p z ⊓ D x z ⊓ D y z := by
  constructor
  · intro h
    refine ⟨h.inh,fun x y => ?_⟩
    have z := h.flat (d.upper x) (d.upper y)
    rw [pair_l d v,pair_l d v] at z
    exact z.symm.trans (iSup_congr fun _ => (g _ _).trans (inf_assoc _ _ _).symm)
  · rintro ⟨a,b⟩
    refine ⟨v,a,fun {u w} j k => le_antisymm (le_inf (pair_mono le_rfl inf_le_left)
      (pair_mono le_rfl inf_le_right)) ?_⟩
    unfold pairing
    rw [inf_comm,g.dist]
    refine iSup_le fun x => ?_
    rw [inf_comm,g.dist]
    refine iSup_le fun y => ?_
    rw [g _ _,g _ _]
    have z : (p x ⊓ u x) ⊓ (p y ⊓ w y) = (u x ⊓ w y) ⊓ (p x ⊓ p y) := by ac_rfl
    rw [z,b,g.dist]
    refine iSup_mono fun i => ?_
    rw [g _ _, Pi.inf_apply]
    have h₁ : u x ⊓ D x i ≤ u i := (g _ _).ge.trans (j x i)
    have h₂ : w y ⊓ D y i ≤ w i := (g _ _).ge.trans (k y i)
    have f : (u x ⊓ w y) ⊓ (p i ⊓ D x i ⊓ D y i) =
        p i ⊓ ((u x ⊓ D x i) ⊓ (w y ⊓ D y i)) := by ac_rfl
    rw [f]
    exact inf_le_inf le_rfl (inf_le_inf h₁ h₂)

noncomputable def frameW (k : Quan Q) (x y : Q) : Q := x ⊔ k.r y ⊥

theorem frameW_low (g : QFrameLaw K) (x : Q) : LowerQ K K.r (frameW K x) := by
  intro a b
  rw [frameW,K.com,(K.gal _).l_sup]
  exact sup_le (((g _ _).le.trans inf_le_right).trans le_sup_left)
    ((K.tr _ _ _).trans le_sup_right)

theorem frameW_pair (g : QFrameLaw K) (x : Q) {u : Q → Q} (v : UpperQ K K.r u) :
    pairing K (frameW K x) u = u ⊥ ⊔ x ⊓ u ⊤ := by
  apply le_antisymm
  · refine iSup_le fun z => ?_
    rw [frameW,K.com,(K.gal _).l_sup]
    refine sup_le (le_sup_of_le_right ?_) (le_sup_of_le_left (v z ⊥))
    rw [g _ _,inf_comm]
    apply inf_le_inf le_rfl
    exact (K.one _).ge.trans ((K.mono le_rfl (K.hom.mpr le_top)).trans (v z ⊤))
  refine sup_le (le_trans ?_ (pair_at K _ _ ⊥)) (le_trans ?_ (pair_at K _ _ ⊤))
  · exact (K.unit _).ge.trans (K.mono (le_sup_of_le_right (K.hom.mpr le_rfl)) le_rfl)
  exact (g _ _).ge.trans (K.mono le_sup_left le_rfl)

theorem general_up_mono {u : Q → Q} (v : UpperQ K K.r u) : Monotone u :=
  fun _ _ h => (K.one _).ge.trans ((K.mono le_rfl (K.hom.mpr h)).trans (v _ _))

theorem frameW_flat (g : QFrameLaw K) (x : Q) : FlatQ K K.r (frameW K x) := by
  refine ⟨frameW_low g x, le_iSup_of_le ⊥ (le_sup_of_le_right (K.hom.mpr le_rfl)),?_⟩
  intro u v a b
  rw [frameW_pair g x (up_inf a b),frameW_pair g x a,frameW_pair g x b]
  exact (g.four (general_up_mono a bot_le) (general_up_mono b bot_le) x).symm

theorem frameW_inc (g : QFrameLaw K) (x : Q) {p : Q → Q} (h : FlatQ K K.r p) :
    incQ K (frameW K x) p = K.r x (p K.e) := by
  have a : ∀ u v, u ≤ v → p v ≤ p u := fun u v j => (K.one _).ge.trans
    ((K.mono le_rfl (K.hom.mpr j)).trans (h.low u v))
  have b := h.inh.trans (iSup_le fun _ => a _ _ bot_le)
  apply le_antisymm
  · exact K.adj.mp ((K.mono le_sup_left le_rfl).trans (inc_at K (frameW K x) p K.e))
  apply inc_iff.mpr
  intro z
  rw [frameW,K.com,(K.gal _).l_sup]
  apply sup_le
  · rw [K.com]
    exact (K.ev _ _).trans (a _ _ (by rw [g.integral]; exact le_top))
  exact (K.mono (le_top.trans (g.integral.ge.trans b)) le_rfl).trans (h.low z ⊥)

theorem frame_approx (g : QFrameLaw K) : ApproxQ K K.r (frameW K) := by
  refine ⟨K.ord,K.sep,fun p _ => ⟨_,val_sup _ _⟩,frameW_flat g,?_⟩
  intro x p a h z
  rw [frameW_inc g x h,z.unique K.ord K.sep (val_at _ h.low)]

theorem frame_sier (g : QFrameLaw K) : Sier K = SigmaQ K K.r := by
  refine top_ext fun u => ⟨sier_sub _,fun h => ?_⟩
  have s : ScottQ K K.r u := h
  have e : u = (fun _ => u ⊥) ⊔ (id ⊓ (fun _ => u ⊤)) :=
    funext fun x => (s.eq K.ord (frameW_flat g x) ((frame_approx g).sup x)).trans
      (frameW_pair g x s.1)
  rw [e]
  exact open_sup (open_const g.integral _ _) ((Sier K).meet (sier_id _) (open_const g.integral _ _))

def claim_68 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), QOrd k d →
    QFrameLaw k → ∀ p, LowerQ k d p → (FlatQ k d p ↔ k.e ≤ ⨆ x, p x ∧
      ∀ x y, p x ⊓ p y = ⨆ z, p z ⊓ d x z ⊓ d y z)

theorem prove_claim_68 : claim_68 := fun _ _ d g _ => frame_directed d g

def claim_69 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), QFrameLaw k →
    FDomain k k.r ∧ ApproxQ k k.r (frameW k) ∧ ∀ x y, belowQ k k.r y x = x ⊔ k.r y ⊥

theorem prove_claim_69 : claim_69 :=
  fun _ g => ⟨approx_iff.mpr ⟨_,frame_approx g⟩,frame_approx g,fun _ _ => (frame_approx g).below _ _⟩

def claim_70 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), QFrameLaw k →
    Sier k = SigmaQ k k.r ∧ Sier k = SigmaQ k (omegaQ (Sier k))

theorem prove_claim_70 : claim_70 :=
  fun _ g => ⟨frame_sier g,by rw [sier_spec];exact frame_sier g⟩

theorem scott_special (f : FDomain K D) : omegaQ (SigmaQ K D) = D := by
  obtain ⟨w,h⟩ := approx_iff.mp f
  funext x y
  refine le_antisymm ?_ (le_iInf fun u => K.adj.mp
    ((show ScottQ K D u.val from u.property).1 x y))
  rw [← h.full x y]
  exact le_iInf fun i => iInf_le (fun u : Opens (SigmaQ K D) => K.r (u.val x) (u.val y))
    (h.elem i)

def claim_71 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), QOrd k d →
    (∀ u, ScottQ k d u ↔ UpperQ k d u ∧
      ∀ p a, FlatQ k d p → QS k d p a → u a = pairing k p u) ∧
    ∃ t : QTop k U, t.isO = ScottQ k d

theorem prove_claim_71 : claim_71 := fun k d g =>
  ⟨fun _ => ⟨fun h => ⟨h.1,fun _ _ a s => h.eq g a s⟩,fun j => ⟨j.1,fun _ _ a s => (j.2 _ _ a s).le⟩⟩,
    ⟨SigmaQ k d,rfl⟩⟩

def claim_72 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), FDomain k d →
    (∀ x, ScottQ k d (belowQ k d x)) ∧
    (∀ u, ScottQ k d u ↔ u = fun x => ⨆ a, k.m (belowQ k d a x) (u a)) ∧
    omegaQ (SigmaQ k d) = d

theorem prove_claim_72 : claim_72 := by
  intro R U _ k d f
  obtain ⟨w,h⟩ := approx_iff.mp f
  have u : ∀ x, ScottQ k d (belowQ k d x) := by
    intro x
    rw [show belowQ k d x = yo w x from funext fun _ => h.below _ _]
    exact h.basic x
  refine ⟨u,fun p => ⟨fun v => ?_,fun e => ?_⟩,scott_special f⟩
  · simp_rw [h.below]
    exact funext fun x => v.eq h.ord (h.ideal x) (h.sup x)
  have a : ∀ i, (SigmaQ k d).isO (fun x => k.m (belowQ k d i x) (p i)) := by
    intro i
    rw [show (fun x => k.m (belowQ k d i x) (p i)) = (fun x => k.m (p i) (belowQ k d i x)) from
      funext fun _ => k.com _ _]
    exact (SigmaQ k d).scal _ (u i)
  exact e.symm ▸ (show ScottQ k d (fun x => ⨆ i, k.m (belowQ k d i x) (p i)) from
    (SigmaQ k d).join _ a)

def claim_73 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), k.e = ⊤ → FDomain k d →
    ∀ p : Pt (SigmaQ k d).mod, ∃ φ, FlatQ k d φ ∧
      (∀ i, ∃ v : Opens (SigmaQ k d), v.val = belowQ k d i ∧ φ i = p.val v) ∧
      (∀ u, UpperQ k d u → pairing k φ u = p.val (oInt (SigmaQ k d) u)) ∧
      ∃ a, QS k d φ a ∧ ∀ u : Opens (SigmaQ k d), p.val u = u.val a

theorem prove_claim_73 : claim_73 := by
  intro R U _ k d e f p
  obtain ⟨w,h⟩ := approx_iff.mp f
  obtain ⟨a,s⟩ := h.dc _ (h.pointflat e p)
  refine ⟨_,h.pointflat e p,fun i => ⟨h.elem i,funext fun _ => (h.below _ _).symm,rfl⟩,
    fun _ u => (h.atpoint p u).symm,a,s,fun u => ?_⟩
  have t : ScottQ k d u.val := u.property
  have b : oInt (SigmaQ k d) u.val = u := Subtype.ext (int_eq u.property)
  exact (congrArg p.val b).symm.trans ((h.atpoint p t.1).trans
    (t.eq h.ord (h.pointflat e p) s).symm)

structure InteriorQ (k : Quan Q) (f : (X → Q) → X → Q) : Prop where
  top : f ⊤ = ⊤
  sub : ∀ u, f u ≤ u
  meet : ∀ u v, f (u ⊓ v) = f u ⊓ f v
  enrich : QFun (incQ k) (incQ k) f
  idem : ∀ u, f (f u) = f u

theorem interior_laws (T : QTop K X) : InteriorQ K (intQ T) := by
  refine ⟨int_eq T.high,int_sub T,int_meet T,?_,fun _ => int_eq (int_open _ _)⟩
  intro u v
  let s := incQ K u v
  have e : (fun x => K.m s (intQ T u x)) ≤ v := fun x =>
    (K.com _ _).le.trans ((K.mono (int_sub T u x) le_rfl).trans (inc_at K u v x))
  exact inc_iff.mpr fun x => (K.com _ _).le.trans (int_le (T.scal s (int_open T u)) e x)

theorem InteriorQ.mono {f : (X → Q) → X → Q} (h : InteriorQ K f) : Monotone f :=
  fun _ _ a => inc_one.mp ((inc_one.mpr a).trans (h.enrich _ _))

def fixedSpace {f : (X → Q) → X → Q} (h : InteriorQ K f) : QTop K X where
  isO := fun u => f u = u
  high := h.top
  meet := fun a b => (h.meet _ _).trans (congrArg₂ (· ⊓ ·) a b)
  join := by
    intro I p u
    refine le_antisymm (h.sub _) (fun x => iSup_le fun i => ?_)
    have e : p i ≤ fun x => ⨆ j, p j x := fun x => le_iSup (fun j => p j x) i
    exact (congrFun (u i) x).ge.trans (h.mono e x)
  scal := by
    intro r u e
    let w := fun x => K.m r (u x)
    have i : r ≤ incQ K u w := inc_iff.mpr fun _ => (K.com _ _).le
    have j := i.trans (h.enrich _ _)
    rw [e] at j
    exact le_antisymm (h.sub _) (fun x => (K.com _ _).le.trans (inc_iff.mp j x))

theorem int_fixed {f : (X → Q) → X → Q} (h : InteriorQ K f) :
    intQ (fixedSpace h) = f := by
  funext u
  apply le_antisymm _ (int_le (T := fixedSpace h) (h.idem u) (h.sub u))
  have e : f (intQ (fixedSpace h) u) = intQ (fixedSpace h) u := int_open (fixedSpace h) u
  exact e.ge.trans (h.mono (int_sub _ _))

theorem int_back (T : QTop K X) : fixedSpace (interior_laws T) = T := by
  refine top_ext fun u => ⟨fun h => ?_,int_eq⟩
  have a : intQ T u = u := h
  exact a ▸ int_open T u

def claim_74 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R),
    (∀ t : QTop k U, InteriorQ k (intQ t)) ∧
    ∃ b : QTop k U ≃ {f : (U → R) → U → R // InteriorQ k f},
      (∀ t, (b t).val = intQ t) ∧ (∀ f u, (b.symm f).isO u ↔ f.val u = u)

theorem prove_claim_74 : claim_74 := by
  intro R U _ k
  exact ⟨interior_laws,⟨fun t => ⟨_,interior_laws t⟩,fun f => fixedSpace f.property,
    int_back,fun f => Subtype.ext (int_fixed f.property)⟩,fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem omega_fun {f : X → Y} (h : ContQ T S f) : QFun (omegaQ T) (omegaQ S) f :=
  fun x y => le_iInf fun p => K.adj.mp (omega_up T (h _ p.property) x y)

theorem omega_eq (d : QOrd K D) : omegaQ (upperSpace K D) = D := by
  funext x y
  apply le_antisymm
  · have a := omega_up (upperSpace K D) (show (upperSpace K D).isO (D x) from d.upper _) x y
    exact (K.unit _).ge.trans ((K.mono (d.id x) le_rfl).trans a)
  exact le_iInf fun u => K.adj.mp ((show UpperQ K D u.val from u.property) _ _)

theorem omega_adj (d : QOrd K D) (T : QTop K Y) (f : X → Y) :
    ContQ (upperSpace K D) T f ↔ QFun D (omegaQ T) f := by
  constructor
  · intro h
    rw [← omega_eq d]
    exact omega_fun h
  exact fun h _ u => up_pull h (omega_up T u)

theorem sep_ord (T : QTop K X) : SepTop T ↔ QSep K (omegaQ T) := by
  rw [sep_iff]
  constructor
  · intro h x y a b
    exact h (Subtype.ext (funext fun u => le_antisymm
      (K.hom.mp (a.trans (iInf_le (fun v : Opens T => K.r (v.val x) (v.val y)) u)))
      (K.hom.mp (b.trans (iInf_le (fun v : Opens T => K.r (v.val y) (v.val x)) u)))))
  · intro h x y a
    have g : ∀ u : Opens T, u.val x = u.val y := fun u => congrFun (congrArg Subtype.val a) u
    exact h (le_iInf fun u => K.hom.mpr (g u).le) (le_iInf fun u => K.hom.mpr (g u).ge)

def claim_75 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (s : QTop k U) (t : QTop k V),
    QOrd k (omegaQ s) ∧ (∀ f, ContQ s t f → QFun (omegaQ s) (omegaQ t) f) ∧
    (SepTop s ↔ QSep k (omegaQ s)) ∧
    (∀ d, QOrd k d → ∀ f : U → V, ContQ (upperSpace k d) t f ↔ QFun d (omegaQ t) f) ∧
    ∀ d : U → U → R, QOrd k d → omegaQ (upperSpace k d) = d

theorem prove_claim_75 : claim_75 :=
  fun _ s _ => ⟨omega_ord _,fun _ h => omega_fun h,sep_ord s,
    fun _ h => omega_adj h _, fun _ => omega_eq⟩

def SpatialQ (A : QMod K X) : Prop := Function.Bijective (epsQ A)

theorem FrameQ.inverse {f : X → Y} {g : Y → X} (h : FrameQ A B f)
    (p : Function.LeftInverse g f) (q : Function.RightInverse g f) : FrameQ B A g := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro I u
    apply p.injective
    rw [q,h.1.1,show f ∘ g ∘ u = u from funext fun _ => q _]
  · intro r y
    apply p.injective
    rw [q,h.1.2,q]
  · exact (congrArg g h.2.1).symm.trans (p _)
  intro x y
  apply p.injective
  rw [q,h.2.2,q,q]

theorem spat_iso (h : SpatialQ A) : ∃ g, FrameQ (Spec A).mod A g ∧
    Function.LeftInverse g (epsQ A) ∧ Function.RightInverse g (epsQ A) := by
  let a := Equiv.ofBijective (epsQ A) h
  exact ⟨a.symm,(eps_frame A).inverse a.left_inv a.right_inv,a.left_inv,a.right_inv⟩

theorem open_spat (T : QTop K X) : SpatialQ T.mod := by
  refine ⟨fun a b h => Subtype.ext (funext fun x => ?_),eps_onto _⟩
  exact congrFun (congrArg Subtype.val h) (T.eta x)

theorem exttop (h : SepTop S) {f g : X → Y} (u : ∀ q : Opens S, q.val ∘ f = q.val ∘ g) : f = g :=
  funext fun x => (sep_iff S).mp h (Subtype.ext (funext fun q => congrFun (u q) x))

theorem reflectQ (T : QTop K X) (h : Sober S) (f : X → Y) (v : ContQ T S f) :
    ∃! g, ContQ (Spec T.mod) S g ∧ g ∘ T.eta = f := by
  obtain ⟨_,j,a,p,_⟩ := eta_iso h
  let g := j ∘ specQ (pull_frame v)
  have u : ContQ (Spec T.mod) S g := a.comp (spec_cont (pull_frame v))
  have e : g ∘ T.eta = f := funext fun x => p (f x)
  refine ⟨g,⟨u,e⟩,?_⟩
  rintro r ⟨b,w⟩
  apply exttop ((sep_iff _).mpr ((sober_iff _).mp h).1)
  intro q
  obtain ⟨x,hx⟩ := b _ q.property
  obtain ⟨y,hy⟩ := u _ q.property
  have t : x = y := by
    apply Subtype.ext
    funext z
    exact (congrFun hx (T.eta z)).trans ((congrArg q.val
      ((congrFun w z).trans (congrFun e z).symm)).trans (congrFun hy (T.eta z)).symm)
  exact hx.symm.trans ((congrArg (hatQ T.mod) t).trans hy)

theorem pull_equiv (T : QTop K X) (h : Sober S) :
    Function.Bijective (fun f : {f : X → Y // ContQ T S f} =>
      (⟨pullQ f.property,pull_frame f.property⟩ : {a // FrameQ S.mod T.mod a})) := by
  refine ⟨fun u v e => Subtype.ext (exttop ((sep_iff _).mpr ((sober_iff _).mp h).1)
    (fun q => congrArg Subtype.val (congrFun (congrArg Subtype.val e) q))),?_⟩
  intro a
  obtain ⟨_,j,c,_,p⟩ := eta_iso h
  let g := homAdj T S.mod a
  refine ⟨⟨j ∘ g.val,c.comp g.property⟩,Subtype.ext (funext fun u => Subtype.ext (funext fun x => ?_))⟩
  exact congrFun (congrArg Subtype.val (p (g.val x))) u

theorem spec_equiv (A : QMod K X) (h : SpatialQ B) :
    Function.Bijective (fun f : {f : X → Y // FrameQ A B f} =>
      (⟨specQ f.property,spec_cont f.property⟩ : {a // ContQ (Spec B) (Spec A) a})) := by
  constructor
  · intro u v e
    refine Subtype.ext (funext fun x => h.1 (Subtype.ext (funext fun p => ?_)))
    exact congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val e) p)) x
  intro a
  obtain ⟨j,c,_,p⟩ := spat_iso h
  let g := (homAdj (Spec B) A).symm a
  refine ⟨⟨j ∘ g.val,c.comp g.property⟩,Subtype.ext (funext fun u => Subtype.ext (funext fun x => ?_))⟩
  exact congrFun (congrArg Subtype.val (p (g.val x))) u

def claim_76 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U),
    (∀ r p x, (t.mod.act r p).val x = k.m (p.val x) r) ∧
    (∀ {I : Type} (f : I → Opens t) x, (t.mod.join f).val x = ⨆ i, (f i).val x) ∧
    t.mod.high.val = ⊤ ∧ (∀ p q, (t.mod.meet p q).val = p.val ⊓ q.val) ∧
    ∀ p q, t.mod.rel p q = incQ k p.val q.val

theorem prove_claim_76 : claim_76 := by
  intro R U _ k t
  refine ⟨fun _ _ _ => k.com _ _,fun _ _ => rfl,t.topval,t.infval,fun p q => ?_⟩
  apply eq_of_forall_le_iff
  intro z
  rw [t.mod.res,inc_iff]
  exact ⟨fun u x => (k.com _ _).le.trans (u x),fun u x => (k.com _ _).le.trans (u x)⟩

def claim_77 : Prop :=
  ∀ {R U V H : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U) (s : QTop k V)
    (r : QTop k H) (f : U → V) (g : V → H) (a : ContQ t s f) (b : ContQ s r g),
    FrameQ s.mod t.mod (pullQ a) ∧ pullQ (b.comp a) = pullQ a ∘ pullQ b ∧
    pullQ (show ContQ t t id from fun _ u => u) = id ∧
    specQ (pull_frame a) ∘ t.eta = s.eta ∘ f ∧
    pullQ (eta_cont t) ∘ epsQ t.mod = id

theorem prove_claim_77 : claim_77 := fun _ _ _ _ _ _ a _ => ⟨pull_frame a,rfl,rfl,rfl,rfl⟩

def claim_78 : Prop :=
  ∀ {R U V H : Type} [CompleteLattice R] (k : Quan R) (a : QMod k U) (b : QMod k V)
    (c : QMod k H) (f : U → V) (g : V → H) (p : FrameQ a b f) (q : FrameQ b c g),
    ContQ (Spec b) (Spec a) (specQ p) ∧ specQ (q.comp p) = specQ p ∘ specQ q ∧
    specQ (FrameQ.fid a) = id ∧ pullQ (spec_cont p) ∘ epsQ a = epsQ b ∘ f ∧
    specQ (eps_frame a) ∘ (Spec a).eta = id

theorem prove_claim_78 : claim_78 := fun _ _ _ _ _ _ p _ => ⟨spec_cont p,rfl,rfl,rfl,rfl⟩

def claim_79 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U) (s : QTop k V),
    Sober (Spec t.mod) ∧ ContQ t (Spec t.mod) t.eta ∧
    (Sober s → ∀ f, ContQ t s f → ∃! g, ContQ (Spec t.mod) s g ∧ g ∘ t.eta = f)

theorem prove_claim_79 : claim_79 := fun _ t _ => ⟨spec_sober _,eta_cont _,fun h => reflectQ t h⟩

def claim_80 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U) (s : QTop k V)
    (a : QMod k U) (b : QMod k V),
    SpatialQ t.mod ∧ Sober (Spec a) ∧
    (SpatialQ b → ∃ g, FrameQ (Spec b).mod b g ∧
      Function.LeftInverse g (epsQ b) ∧ Function.RightInverse g (epsQ b)) ∧
    (Sober s → QHomeo s (Spec s.mod) s.eta) ∧
    (Sober s → Function.Bijective (fun f : {f : U → V // ContQ t s f} =>
      (⟨pullQ f.property,pull_frame f.property⟩ : {j // FrameQ s.mod t.mod j}))) ∧
    (SpatialQ b → Function.Bijective (fun f : {f : U → V // FrameQ a b f} =>
      (⟨specQ f.property,spec_cont f.property⟩ : {j // ContQ (Spec b) (Spec a) j})))

theorem prove_claim_80 : claim_80 := fun _ t _ a _ => ⟨open_spat t,spec_sober a,spat_iso,eta_iso,pull_equiv t,spec_equiv a⟩

def LatticeMapQ (A : QMod K X) (B : QMod K Y) (f : X → Y) : Prop :=
  (∀ {I : Type} (p : I → X), f (A.join p) = B.join (f ∘ p)) ∧
  f A.high = B.high ∧ ∀ x y, f (A.meet x y) = B.meet (f x) (f y)

def ModDistributes (A : QMod K X) : Prop :=
  ∀ x {I : Type} (p : I → X), A.meet x (A.join p) = A.join (fun i => A.meet x (p i))

def SliceQ (A : QMod K X) (i : Q → X) : Prop :=
  ModDistributes A ∧ LatticeMapQ K.self A i ∧ ∀ r x, A.act r x = A.meet x (i r)

theorem QMod.mt (A : QMod K X) (x : X) : A.meet x A.high = x :=
  A.anti (A.glb.mp (A.refl _)).1 (A.glb.mpr ⟨A.refl x,A.le_high _⟩)

theorem QMod.cm (A : QMod K X) (x y : X) : A.meet x y = A.meet y x := by
  have v : ∀ u w, A.le (A.meet u w) (A.meet w u) := fun _ _ =>
    A.glb.mpr (A.glb.mp (A.refl _)).symm
  exact A.anti (v _ _) (v _ _)

theorem QMod.ma (A : QMod K X) (x y z : X) :
    A.meet (A.meet x y) z = A.meet x (A.meet y z) := by
  apply A.anti <;> repeat rw [A.glb]
  · have h := A.glb.mp (A.refl (A.meet (A.meet x y) z))
    exact ⟨(A.glb.mp h.1).1,(A.glb.mp h.1).2,h.2⟩
  · have h := A.glb.mp (A.refl (A.meet x (A.meet y z)))
    exact ⟨⟨h.1,(A.glb.mp h.2).1⟩,(A.glb.mp h.2).2⟩

def sliceUnit (A : QMod K X) (r : Q) := A.act r A.high

theorem from_linear (g : QFrameLaw K) (h : ∀ x, LinearQ A A (A.meet x)) :
    SliceQ A (sliceUnit A) := by
  refine ⟨fun x _ p => (h x).1 p,⟨fun _ => A.lin _ _,?_,?_⟩,?_⟩
  · rw [K.high,← g.integral]
    exact A.unit _
  · intro r s
    rw [K.meet,sliceUnit,sliceUnit,sliceUnit,(h _).2,A.mt,A.assoc,K.com,g _ _]
  intro r x
  rw [sliceUnit,(h x).2,A.mt]

theorem slice_linear {i : Q → X} (h : SliceQ A i) (x : X) : LinearQ A A (A.meet x) :=
  ⟨h.1 x,fun r y => by rw [h.2.2,h.2.2,A.ma]⟩

theorem slice_hom {i : Q → X} {j : Q → Y} (u : SliceQ A i) (v : SliceQ B j) (f : X → Y) :
    FrameQ A B f ↔ LatticeMapQ A B f ∧ f ∘ i = j := by
  constructor
  · intro h
    refine ⟨⟨h.1.1,h.2⟩,funext fun r => ?_⟩
    have eq := h.1.2 r A.high
    rw [u.2.2,v.2.2,h.2.1,A.cm,A.mt,B.cm,B.mt] at eq
    exact eq
  rintro ⟨h,l⟩
  refine ⟨⟨h.1,fun r x => ?_⟩,h.2⟩
  rw [u.2.2,v.2.2,h.2.2,show f (i r) = j r from congrFun l r]

theorem spatial_linear (g : QFrameLaw K) (a : SpatialQ A) (x : X) :
    LinearQ A A (A.meet x) := by
  constructor
  · intro I p
    apply a.1
    apply Subtype.ext
    funext u
    change u.val (A.meet _ _) = u.val (A.join _)
    rw [u.property.2.2,u.property.1.1,u.property.1.1,K.meet]
    change u.val x ⊓ (⨆ i, u.val (p i)) = ⨆ i, u.val (A.meet x (p i))
    simp_rw [g.dist,u.property.2.2,K.meet]
  intro r y
  apply a.1
  apply Subtype.ext
  funext u
  change u.val (A.meet _ _) = u.val (A.act r _)
  rw [u.property.2.2,u.property.1.2,u.property.1.2,u.property.2.2,K.meet,K.meet]
  change u.val x ⊓ K.m r (u.val y) = K.m r (u.val x ⊓ u.val y)
  rw [g _ _,g _ _,inf_left_comm]

theorem self_spatial (k : Quan Q) : SpatialQ k.self := by
  refine ⟨fun x y h => ?_,eps_onto _⟩
  exact congrFun (congrArg Subtype.val h) (⟨id,FrameQ.fid k.self⟩ : Pt k.self)

theorem self_meet_iff (k : Quan Q) (h : k.e = ⊤) :
    (∀ r, LinearQ k.self k.self (fun x => r ⊓ x)) ↔ QFrameLaw k := by
  constructor
  · intro v a b
    have w : b ⊓ k.m a k.e = k.m a (b ⊓ k.e) := (v b).2 a k.e
    rw [k.one,h,inf_top_eq,inf_comm] at w
    exact w.symm
  intro v r
  rw [show (fun x => r ⊓ x) = k.self.meet r from funext fun x => (k.meet _ _).symm]
  exact spatial_linear v (self_spatial k) r

structure FrMap {V : Type} [CompleteLattice V] (i : Q → V) : Prop where
  high : i ⊤ = ⊤
  meet : ∀ x y, i (x ⊓ y) = i x ⊓ i y
  join : ∀ {I : Type} (p : I → Q), i (⨆ j, p j) = ⨆ j, i (p j)

noncomputable def modSlice [CompleteLattice X] (g : QFrameLaw K) (a : DistQ X)
    {i : Q → X} (v : FrMap i) : QMod K X where
  le := (· ≤ ·)
  refl := fun _ => le_rfl
  trans := le_trans
  anti := le_antisymm
  join := iSup
  lub := fun _ _ => iSup_le_iff
  act := fun r x => x ⊓ i r
  unit := fun x => by rw [g.integral,v.high,inf_top_eq]
  assoc := fun r s x => by rw [g _ _,v.meet,inf_assoc,inf_comm (i s)]
  lin := fun p x => by rw [v.join,a]
  dist := fun r p => by
    rw [inf_comm,a]
    exact iSup_congr fun _ => inf_comm _ _

theorem mod_slice_gen [CompleteLattice X] (g : QFrameLaw K) (a : DistQ X)
    {i : Q → X} (v : FrMap i) : SliceQ (modSlice g a v) i := by
  let M := modSlice g a v
  have m : ∀ x y, M.meet x y = x ⊓ y :=
    fun x y => eq_of_forall_le_iff fun _ => M.glb.trans le_inf_iff.symm
  have t : M.high = ⊤ := top_unique (M.le_high ⊤)
  change SliceQ M i
  refine ⟨?_,⟨v.join,by rw [K.high,t,v.high],?_⟩,fun _ _ => (m _ _).symm⟩
  · intro x I p
    simp_rw [m]
    exact a _ _
  intro r s
  rw [K.meet,m,v.meet]

theorem open_slice (g : QFrameLaw K) (T : QTop K X) :
    SliceQ T.mod (sliceUnit T.mod) :=
  from_linear g (spatial_linear g (open_spat T))

theorem self_slice (g : QFrameLaw K) : SliceQ K.self id := by
  rw [show (id : Q → Q) = sliceUnit K.self from funext fun r => by
    change r = K.m r K.self.high
    rw [K.high,← g.integral,K.one]]
  exact from_linear g (spatial_linear g (self_spatial K))

def claim_81 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U), QFrameLaw k →
    ModDistributes t.mod ∧ LatticeMapQ k.self t.mod (sliceUnit t.mod) ∧
    (∀ r x, (sliceUnit t.mod r).val x = r) ∧ ∀ p,
    FrameQ t.mod k.self p ↔ LatticeMapQ t.mod k.self p ∧ p ∘ sliceUnit t.mod = id

theorem prove_claim_81 : claim_81 := by
  intro R U _ k t h
  have a := open_slice h t
  refine ⟨a.1,a.2.1,?_,slice_hom a (self_slice h)⟩
  intro r x
  change k.m r (t.mod.high.val x) = r
  rw [t.topval]
  change k.m r ⊤ = r
  rw [← h.integral,k.one]

def claim_82 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] [CompleteLattice U] (k : Quan R), QFrameLaw k →
    DistQ U → ∀ i : R → U, FrMap i → ∃ a : QMod k U, SliceQ a i ∧
    (∀ x y, a.le x y ↔ x ≤ y) ∧ (∀ r x, a.act r x = x ⊓ i r)

theorem prove_claim_82 : claim_82 :=
  fun _ h a _ v => ⟨modSlice h a v,mod_slice_gen h a v,fun _ _ => Iff.rfl,fun _ _ => rfl⟩

def claim_83 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (a : QMod k U) (b : QMod k V),
    QFrameLaw k → ((∃ i, SliceQ a i) ↔ ∀ x, LinearQ a a (a.meet x)) ∧
    (SpatialQ a → SliceQ a (sliceUnit a)) ∧
    ∀ i j, SliceQ a i → SliceQ b j → ∀ f,
     FrameQ a b f ↔ LatticeMapQ a b f ∧ f ∘ i = j

theorem prove_claim_83 : claim_83 :=
  fun _ _ _ h => ⟨⟨fun ⟨_,v⟩ => slice_linear v,fun v => ⟨_,from_linear h v⟩⟩,
    fun a => from_linear h (spatial_linear h a),fun _ _ u v => slice_hom u v⟩

def claim_84 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R), k.e = ⊤ → SpatialQ k.self ∧
    ((∀ r, LinearQ k.self k.self (fun x => r ⊓ x)) ↔ QFrameLaw k)

theorem prove_claim_84 : claim_84 := fun k h => ⟨self_spatial k,self_meet_iff k h⟩

noncomputable def funMod (k : Quan Q) (X : Type) : QMod k (X → Q) where
  le := (· ≤ ·)
  refl := fun _ => le_rfl
  trans := le_trans
  anti := le_antisymm
  join := fun p x => ⨆ i, p i x
  lub := fun p _ => ⟨fun h i x => (le_iSup (fun j => p j x) i).trans (h x),
    fun h x => iSup_le fun i => h i x⟩
  act := fun r p x => k.m r (p x)
  unit := fun _ => funext fun _ => k.unit _
  assoc := fun _ _ _ => funext fun _ => (k.asc _ _ _).symm
  lin := fun _ _ => funext fun _ => k.sup' _ _
  dist := fun _ _ => funext fun _ => k.sup _ _

theorem funrel (k : Quan Q) (X : Type) : (funMod k X).rel = incQ k := by
  funext p q
  apply eq_of_forall_le_iff
  intro z
  rw [QMod.res,inc_iff]
  exact ⟨fun u x => (k.com _ _).le.trans (u x),fun u x => (k.com _ _).le.trans (u x)⟩

noncomputable abbrev QMod.lattice (A : QMod K X) : CompleteLattice X := by
  let _ : PartialOrder X := {
    le := A.le
    le_refl := A.refl
    le_trans := fun _ _ _ => A.trans
    le_antisymm := fun _ _ => A.anti }
  let _ : SupSet X := ⟨fun s => A.join (fun i : s => i.val)⟩
  apply completeLatticeOfSup
  intro s
  exact ⟨fun x h => A.jle (fun i : s => i.val) ⟨x,h⟩,
    fun _ h => (A.lub _ _).mpr fun i => h i.property⟩

theorem QMod.lattice_join (A : QMod K X) {I : Type} (p : I → X) :
    let _ := A.lattice
    A.join p = ⨆ i, p i := by
  let _ := A.lattice
  apply eq_of_forall_ge_iff
  intro z
  rw [iSup_le_iff]
  exact A.lub _ _

def boolQ : Quan Prop where
  m := And
  r := fun x y => (x → y)
  e := True
  unit := true_and
  com := fun _ _ => propext and_comm
  asc := fun _ _ _ => propext and_assoc
  adj := ⟨fun h v u => h ⟨u,v⟩,fun h p => h p.2 p.1⟩

noncomputable def truthMod (X : Type) [CompleteLattice X] : QMod boolQ X where
  le := (· ≤ ·)
  refl := fun _ => le_rfl
  trans := le_trans
  anti := le_antisymm
  join := iSup
  lub := fun _ _ => iSup_le_iff
  act := fun r x => ⨆ _ : r, x
  unit := fun x => (show (⨆ _ : True, x) = x from iSup_const)
  assoc := by
    intro r s x
    apply eq_of_forall_ge_iff
    intro z
    simp only [iSup_le_iff]
    exact ⟨fun h u => h u.1 u.2,fun h v w => h ⟨v,w⟩⟩
  lin := by
    intro I p x
    apply eq_of_forall_ge_iff
    intro z
    simp only [iSup_Prop_eq,iSup_le_iff,forall_exists_index]
  dist := fun _ _ => iSup_comm

theorem bool_rep (A : QMod boolQ X) (r : Prop) (x : X) :
    A.act r x = A.join (fun _ : PLift r => x) := by
  have e : r = ⨆ _ : PLift r, boolQ.e := by
    rw [iSup_Prop_eq]
    exact propext ⟨fun h => ⟨⟨h⟩,trivial⟩,fun ⟨i,_⟩ => i.down⟩
  exact (congrArg (fun v => A.act v x) e).trans ((A.lin _ x).trans
    (congrArg (fun p : PLift r → X => A.join p) (funext fun _ => A.unit _)))

theorem boolean_law (A : QMod boolQ X) (B : QMod boolQ Y) (f : X → Y) :
    LinearQ A B f ↔ ∀ {I : Type} (p : I → X), f (A.join p) = B.join (f ∘ p) := by
  refine ⟨And.left,fun g => ⟨g,fun r x => ?_⟩⟩
  rw [bool_rep,bool_rep,g]
  rfl

def claim_85 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R),
    (∀ r (u : U → R) x, ((funMod k U).act r u) x = k.m r (u x)) ∧
    (funMod k U).rel = incQ k ∧ k.self.rel = k.r

theorem prove_claim_85 : claim_85 := by
  intro R U _ k
  refine ⟨fun _ _ _ => rfl,funrel k U,?_⟩
  funext x y
  apply eq_of_forall_le_iff
  intro z
  rw [k.self.res]
  exact k.cut

def claim_86 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (a : QMod k U),
    ∃ l : CompleteLattice U, let _ := l
      (∀ x y, a.le x y ↔ x ≤ y) ∧ (∀ {I : Type} (p : I → U), a.join p = ⨆ i, p i) ∧
      a.high = ⊤ ∧ (∀ x y, a.meet x y = x ⊓ y)

theorem prove_claim_86 : claim_86 := by
  intro R U _ k a
  let _ := a.lattice
  exact ⟨a.lattice,fun _ _ => Iff.rfl,a.lattice_join,top_unique (a.le_high _),
    fun x y => eq_of_forall_le_iff fun z => (a.glb (x := x) (y := y) (z := z)).trans
      (show z ≤ x ∧ z ≤ y ↔ z ≤ x ⊓ y from le_inf_iff.symm)⟩

def claim_87 : Prop :=
  (∀ (U : Type) [CompleteLattice U], ∃ a : QMod boolQ U,
    (∀ x y, a.le x y ↔ x ≤ y) ∧ (∀ {I : Type} (p : I → U), a.join p = ⨆ i, p i)) ∧
  (∀ {U : Type} (a : QMod boolQ U) (r : Prop) x, a.act r x = a.join (fun _ : PLift r => x)) ∧
  ∀ {U V : Type} (a : QMod boolQ U) (b : QMod boolQ V) (f : U → V),
    (LinearQ a b f ↔ ∀ {I : Type} (p : I → U), f (a.join p) = b.join (f ∘ p)) ∧
    (FrameQ a b f ↔ LatticeMapQ a b f)

theorem prove_claim_87 : claim_87 := by
  refine ⟨fun U _ => ⟨truthMod U,fun _ _ => Iff.rfl,fun _ => rfl⟩,bool_rep,?_⟩
  intro U V a b f
  exact ⟨boolean_law a b f,and_congr_left' (boolean_law a b f)⟩

theorem impl_upper (l : Law P) {x y : U} (h : x < y) :
    ContinuousAt (Function.uncurry (res P)) (x,y) := by
  apply (continuousAt_const (y := (⊤ : U))).congr
  filter_upwards [(isOpen_lt (continuous_fst (X := U) (Y := U)) continuous_snd).mem_nhds
    (show (x,y) ∈ {z : U × U | z.1 < z.2} from h)] with z a
  exact (l.rtop.mpr (show z.1 < z.2 from a).le).symm

theorem impl_top (l : Law P) (x : U) :
    ContinuousAt (Function.uncurry (res P)) (x,⊤) := by
  change Tendsto (Function.uncurry (res P)) (𝓝 (x,⊤)) (𝓝 (res P x ⊤))
  rw [l.rtop.mpr le_top]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (continuous_snd.tendsto (x,(⊤ : U))) tendsto_const_nhds
    (Eventually.of_forall fun _ => l.right _ _) (Eventually.of_forall fun _ => le_top)

theorem impl_bad (l : Law P) {x : U} (h : x < ⊤) (a : ∀ y, x < y → res P y x = x) :
    ¬ ContinuousAt (Function.uncurry (res P)) (x,x) := by
  intro q
  obtain ⟨u,_,v,t⟩ := exists_seq_strictAnti_tendsto' h
  have e : Tendsto (fun i => res P (u i) x) atTop (𝓝 (res P x x)) :=
    q.tendsto.comp (t.prodMk_nhds tendsto_const_nhds)
  rw [l.rs] at e
  exact h.ne' (tendsto_nhds_unique_of_eventuallyEq e tendsto_const_nhds
    (Eventually.of_forall fun i => a (u i) (v i).1))

theorem min_cont_res (x y : U) :
    ContinuousAt (Function.uncurry (res min)) (x,y) ↔ x ≠ y ∨ x = ⊤ := by
  constructor
  · intro h
    by_contra! w
    rcases w with ⟨rfl,g⟩
    exact impl_bad min_law (lt_top_iff_ne_top.mpr g)
      (fun _ n => min_res.trans (ite_eq_right n.not_ge)) h
  intro v
  rcases lt_trichotomy x y with j|j|j
  · exact impl_upper min_law j
  · subst y
    rw [v.resolve_left (not_not.mpr rfl)]
    exact impl_top min_law _
  apply continuous_snd.continuousAt.congr
  filter_upwards [(isOpen_lt (continuous_snd (X := U) (Y := U)) continuous_fst).mem_nhds
    (show (x,y) ∈ {z : U × U | z.2 < z.1} from j)] with z a
  exact (min_res.trans (ite_eq_right (show z.2 < z.1 from a).not_ge)).symm

theorem pr_res_zero (x : U) (u : ⊥ < x) : res prodU x ⊥ = ⊥ := by
  apply Subtype.ext
  rw [prod_res,ite_eq_right u.not_ge]
  exact zero_div _

theorem pr_res_pos (x y : U) (u : ⊥ < x) :
    (res prodU x y).val = min 1 (y.val / x.val) := by
  have g : 0 < x.val := u
  rw [prod_res]
  split
  · rename_i h
    exact (min_eq_left ((one_le_div g).mpr h)).symm
  rename_i h
  exact (min_eq_right ((div_le_one g).mpr (lt_of_not_ge h).le)).symm

theorem pr_cont_res (x y : U) :
    ContinuousAt (Function.uncurry (res prodU)) (x,y) ↔ x ≠ ⊥ ∨ y ≠ ⊥ := by
  let l := prod_tri.law prod_cont
  constructor
  · intro h
    by_contra! w
    rw [w.1,w.2] at h
    exact impl_bad l bot_lt_top pr_res_zero h
  intro w
  rcases eq_or_ne x ⊥ with m|m
  · subst x
    exact impl_upper l (bot_lt_iff_ne_bot.mpr (w.resolve_left (not_not.mpr rfl)))
  have u := bot_lt_iff_ne_bot.mpr m
  have c₁ : ContinuousAt (fun z : U × U => z.1.val) (x,y) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have c₂ : ContinuousAt (fun z : U × U => z.2.val) (x,y) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  rw [IsInducing.subtypeVal.continuousAt_iff]
  have p : ContinuousAt (fun z : U × U => min (1 : ℝ) (z.2.val / z.1.val)) (x,y) :=
    continuousAt_const.inf (c₂.div c₁ (show 0 < x.val from u).ne')
  apply p.congr
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually (eventually_gt_nhds u)] with z e
  exact (pr_res_pos _ _ e).symm

theorem luka_cont_res : Continuous (Function.uncurry (res luka)) := by
  rw [IsInducing.subtypeVal.continuous_iff]
  change Continuous (fun z : U × U => (res luka z.1 z.2).val)
  simp_rw [luka_res]
  exact continuous_const.min ((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).add (continuous_subtype_val.comp continuous_snd))

def claim_88 : Prop :=
  Tri (min : Op) ∧ Cont (min : Op) ∧ ∀ (x y : U),
    min x y = x ⊓ y ∧ res min x y = (if x ≤ y then ⊤ else y) ∧
    (ContinuousAt (Function.uncurry (res min)) (x,y) ↔ x ≠ y ∨ x = ⊤)

theorem prove_claim_88 : claim_88 :=
  ⟨min_tri,min_cont,fun x y => ⟨rfl,min_res,min_cont_res x y⟩⟩

def claim_89 : Prop :=
  Tri prodU ∧ Cont prodU ∧ ∀ (x y : U), (prodU x y).val = x.val * y.val ∧
    (res prodU x y).val = (if x ≤ y then 1 else y.val / x.val) ∧
    (ContinuousAt (Function.uncurry (res prodU)) (x,y) ↔ x ≠ ⊥ ∨ y ≠ ⊥)

theorem prove_claim_89 : claim_89 :=
  ⟨prod_tri,prod_cont,fun x y => ⟨rfl,prod_res x y,pr_cont_res x y⟩⟩

def claim_90 : Prop :=
  Tri luka ∧ Cont luka ∧ Continuous (Function.uncurry (res luka)) ∧ ∀ (x y : U),
    (luka x y).val = max 0 (x.val+y.val-1) ∧ (res luka x y).val = min 1 (1-x.val+y.val)

theorem prove_claim_90 : claim_90 :=
  ⟨luka_tri,luka_cont,luka_cont_res,fun x y => ⟨rfl,luka_res x y⟩⟩

structure BLLaws {V : Type} [Lattice V] [BoundedOrder V] (m r : V → V → V) : Prop where
  unit : ∀ x, m ⊤ x = x
  com : ∀ x y, m x y = m y x
  assoc : ∀ x y z, m (m x y) z = m x (m y z)
  adj : ∀ x y z, m x y ≤ z ↔ y ≤ r x z
  divis : ∀ x y, m x (r x y) = x ⊓ y
  prelin : ∀ x y, r x y ⊔ r y x = ⊤

def gimp {V : Type} [LinearOrder V] [OrderTop V] (x y : V) : V :=
  if x ≤ y then ⊤ else y

theorem bl_chain (V : Type) [LinearOrder V] [BoundedOrder V] : BLLaws (min : V → V → V) gimp := by
  refine ⟨fun _ => min_eq_right le_top,min_comm,min_assoc,?_,?_,?_⟩
  · intro x y z
    by_cases v : x ≤ z
    · simp [gimp,v,min_le_iff]
    simp [gimp,v,min_le_iff]
  · intro x y
    by_cases v : x ≤ y
    · rw [gimp,ite_eq_left v,min_eq_left le_top,inf_eq_left.mpr v]
    rw [gimp,ite_eq_right v]
  intro x y
  rcases le_total x y with e|e
  · rw [gimp,ite_eq_left e,top_sup_eq]
  rw [show gimp y x = ⊤ from ite_eq_left e,sup_top_eq]

abbrev SplitChain := ℕ ⊕ₗ ℕᵒᵈ

def leftSide (n : ℕ) : SplitChain := toLex (Sum.inl n)
def rightSide (n : ℕ) : SplitChain := toLex (Sum.inr (OrderDual.toDual n))

theorem split_gap : ¬ ∃ a, IsLUB (range leftSide) a := by
  rintro ⟨a,u,v⟩
  change ℕ ⊕ ℕᵒᵈ at a
  cases a with
  | inl n =>
    exact (Nat.not_succ_le_self n) (Sum.Lex.inl_le_inl_iff.mp (u (mem_range_self (n+1))))
  | inr n =>
    have w : rightSide (n.ofDual+1) ∈ upperBounds (range leftSide) := by
      rintro _ ⟨x,rfl⟩
      exact (Sum.Lex.inl_lt_inr _ _).le
    have m := v w
    exact (Nat.not_succ_le_self n.ofDual) (show n.ofDual+1 ≤ n.ofDual from
      (Sum.Lex.inr_le_inr_iff (α := ℕ) (β := ℕᵒᵈ) (a := n)
        (b := OrderDual.toDual (n.ofDual+1))).mp m)

def claim_91 : Prop :=
  ∀ {V : Type} [Lattice V] [BoundedOrder V] (m r : V → V → V), BLLaws m r →
    ∀ s : Set V, ∃ x, IsLUB s x

theorem refute_claim_91 : ¬ claim_91 :=
  fun h => by
    have v : ∀ (V : Type) [LinearOrder V] [BoundedOrder V] (s : Set V), ∃ x, IsLUB s x :=
      fun V _ _ => h _ _ (bl_chain V)
    exact split_gap (v SplitChain (range leftSide))

def claim_92 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (m r : R → R → R), BLLaws m r →
    ∃ k : Quan R, k.m = m ∧ k.r = r ∧ k.e = ⊤

theorem prove_claim_92 : claim_92 := by
  intro R _ m r h
  exact ⟨⟨m,⊤,r,h.unit,h.com,h.assoc,h.adj _ _ _⟩,rfl,rfl,rfl⟩

theorem lc_of_down {T : Op} (t : Tri T)
    (d : ∀ {x u v : U}, x < T u v → ∃ a < u, x < T a v) : LC T := by
  intro u v
  refine tendsto_order.mpr ⟨fun x h => ?_, fun x h => ?_⟩
  · obtain ⟨a, au, xa⟩ := d h
    filter_upwards [Ioc_mem_nhdsLE au] with z hz
    exact xa.trans_le (t.mono hz.1.le le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (t.mono hz le_rfl).trans_lt h

theorem quanT (k : Quan U) (e : k.e = ⊤) : Law k.m := by
  have t : Tri k.m := ⟨⟨fun x => by rw [← e,k.one],k.com,fun h j => k.mono h j⟩,k.asc⟩
  refine ⟨t,lc_of_down t ?_⟩
  intro x u v h
  have g : k.r v x < u := lt_of_not_ge fun j => h.not_ge (k.cut.mpr j)
  obtain ⟨a,i,j⟩ := exists_between g
  exact ⟨a,j,lt_of_not_ge fun z => i.not_ge (k.cut.mp z)⟩

def claim_93 : Prop := ∀ p : Op, (Tri p ∧ LC p) ↔ ∃ k : Quan U, k.e = ⊤ ∧ p = k.m

theorem prove_claim_93 : claim_93 := by
  intro p
  constructor
  · rintro ⟨t,c⟩
    exact ⟨(show Law p from ⟨t,c⟩).q,rfl,rfl⟩
  rintro ⟨k,e,rfl⟩
  exact ⟨(quanT k e).toTri,(quanT k e).lc⟩

def claim_94 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (m : R → R → R) (e : R),
    (∃ k : Quan R, k.m = m ∧ k.e = e) ↔
    (∀ x, m e x = x) ∧ (∀ x y, m x y = m y x) ∧
    (∀ x y z, m (m x y) z = m x (m y z)) ∧
    (∀ {I : Type} (x : R) (p : I → R), m x (⨆ i, p i) = ⨆ i, m x (p i)) ∧
    (∀ {I : Type} (x : R) (p : I → R), m (⨆ i, p i) x = ⨆ i, m (p i) x)

theorem prove_claim_94 : claim_94 := by
  intro R _ m e
  constructor
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨k.unit,k.com,k.asc,k.sup,k.sup'⟩
  rintro ⟨u,c,s,j,_⟩
  let r := fun x z => ⨆ i : {v // m x v ≤ z}, i.val
  have mono : ∀ x, Monotone (m x) := by
    intro x a b k
    let f : Bool → R := fun t => if t then a else b
    have t : iSup f = b := le_antisymm (iSup_le fun v => by cases v <;> simp [f,k])
      (le_iSup f false)
    exact le_trans (le_iSup (fun v => m x (f v)) true) ((j x f).ge.trans_eq (congrArg (m x) t))
  refine ⟨⟨m,e,r,u,c,s,?_⟩,rfl,rfl⟩
  intro x y z
  refine ⟨fun h => le_iSup (fun a : {v // m x v ≤ z} => a.val) ⟨y,h⟩,
    fun h => (mono _ h).trans ?_⟩
  rw [show r x z = _ from rfl,j]
  exact iSup_le fun i => i.property

def claim_95 : Prop :=
  ∀ (p : Op), Tri p → Cont p → BLLaws p (res p)

theorem prove_claim_95 : claim_95 := by
  intro p t c
  let l := t.law c
  refine ⟨t.unit,t.comm,t.assoc,fun _ _ _ => l.gc.symm,?_,?_⟩
  · intro x y
    rcases le_total x y with h|h
    · rw [l.rtop.mpr h,t.one,inf_eq_left.mpr h]
    rw [inf_eq_right.mpr h,div_eq l c h]
  intro x y
  rcases le_total x y with h|h
  · rw [l.rtop.mpr h,top_sup_eq]
  rw [l.rtop.mpr h,sup_top_eq]

noncomputable def segClip {a b : U} [Fact (a ≤ b)] (x : U) : Icc a b :=
  ⟨min b (max a x),le_min Fact.out (le_max_left _ _),min_le_left _ _⟩

noncomputable def segExtend {a b : U} [Fact (a ≤ b)] (v : Icc a b → Icc a b) (x : U) : U :=
  if x < a then x else (v (segClip x)).val

theorem extend_low {a b : U} [Fact (a ≤ b)] (v : Icc a b → Icc a b) (x : Icc a b) :
    segExtend v x.val = (v x).val := by
  rw [segExtend,ite_eq_right x.property.1.not_gt]
  have e : (segClip x.val : Icc a b) = x := by
    apply Subtype.ext
    change min b (max a x.val) = x.val
    rw [max_eq_right x.property.1,min_eq_right x.property.2]
  rw [e]

theorem clip_prod (l : Law P) (c : Cont P) {b x : U} (j : IdemT P b)
    (h : x ≤ b) (y : U) : P x (min b y) = P x y := by
  rw [← idem_mul l.toTri c j,← l.assoc,l.comm x b,idem_mul l.toTri c j,min_eq_right h]

theorem seg_coweight (l : Law P) (c : Cont P) {a b : U} [Fact (a ≤ b)] (i : IdemT P a)
    (j : IdemT P b) {v : Icc a b → Icc a b}
    (h : UpperQ (segQ l c i j) (segQ l c i j).r v) :
    UpperQ l.q (res P) (segExtend v) := by
  intro x y
  change P (segExtend v x) (res P x y) ≤ segExtend v y
  unfold segExtend
  rcases lt_or_ge x a with w|w
  · rw [ite_eq_left w]
    split
    · exact l.mulres _ _
    exact (l.fst _ _).trans (w.le.trans (v (segClip y)).property.1)
  rw [ite_eq_right w.not_gt]
  rcases lt_or_ge y a with u|u
  · rw [ite_eq_left u,idem_below_res l c i w u]
    exact l.snd _ _
  rw [ite_eq_right u.not_gt,← clip_prod l c j (v (segClip x)).property.2]
  apply le_trans _ (show P (v (segClip x)).val
    (min b (res P (segClip x : Icc a b).val (segClip y : Icc a b).val)) ≤ (v (segClip y)).val
    from h (segClip x) (segClip y))
  apply l.mono le_rfl
  apply min_le_min le_rfl
  rw [l.gc]
  change P (min b (max a x)) _ ≤ min b (max a y)
  rw [max_eq_right w,max_eq_right u]
  exact le_min ((l.fst _ _).trans (min_le_left _ _))
    ((l.mono (min_le_right _ _) le_rfl).trans (l.mulres _ _))

theorem seg_pair_eq (l : Law P) (c : Cont P) {a b : U} [Fact (a ≤ b)]
    (i : IdemT P a) (j : IdemT P b) {p : U → U} (h : LowerQ l.q (res P) p)
    {ρ : Icc a b → Icc a b} (e : ∀ z, (ρ z).val = min b (p z.val))
    (v : Icc a b → Icc a b) :
    (pairing (segQ l c i j) ρ v).val = pairing l.q p (segExtend v) := by
  have eq (z : Icc a b) : P (ρ z).val (v z).val = P (p z.val) (v z).val := by
    rw [e,l.comm,clip_prod l c j (v z).property.2,l.comm]
  have q : (pairing (segQ l c i j) ρ v).val =
      ⨆ z : Icc a b, P (p z.val) (v z).val := by
    unfold pairing
    rw [Set.Icc.coe_iSup (show a ≤ b from Fact.out)]
    exact iSup_congr eq
  apply le_antisymm
  · rw [q]
    refine iSup_le fun z => le_trans ?_ (pair_at _ _ _ z.val)
    rw [extend_low]
    exact le_rfl
  apply iSup_le
  intro x
  change P (p x) (segExtend v x) ≤ _
  rcases lt_or_ge x a with u|u
  · rw [segExtend,ite_eq_left u]
    exact (l.snd _ _).trans (u.le.trans (pairing (segQ l c i j) ρ v).property.1)
  rw [q]
  rcases le_total x b with w|w
  · let z : Icc a b := ⟨x,u,w⟩
    apply le_iSup_of_le z
    exact (congrArg (P (p x)) (extend_low v z)).le
  rw [segExtend,ite_eq_right u.not_gt]
  apply le_iSup_of_le (segClip x)
  exact l.mono (low_anti l h ((segClip x : Icc a b).property.2.trans w)) le_rfl

def claim_96 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) (a b : U) [Fact (a ≤ b)]
    (i : IdemT p a) (j : IdemT p b) (v : Icc a b → Icc a b),
    let k := segQ (t.law c) c i j
    UpperQ k k.r v → UpperQ (t.law c).q (res p) (segExtend v) ∧
    (∀ x, x < a → segExtend v x = x) ∧ (∀ x : Icc a b, segExtend v x.val = (v x).val) ∧
    (∀ x, b < x → segExtend v x = (v ⊤).val)

theorem prove_claim_96 : claim_96 := by
  intro p t c a b r i j v _ h
  refine ⟨seg_coweight (t.law c) c i j h,fun _ f => ite_eq_left f,extend_low v,?_⟩
  intro x e
  have g : a ≤ x := r.out.trans e.le
  have w : (segClip x : Icc a b) = ⊤ := by
    apply Subtype.ext
    change min b (max a x) = b
    rw [max_eq_right g,min_eq_left e.le]
  rw [segExtend,ite_eq_right g.not_gt,w]

def claim_97 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) (a b : U) [Fact (a ≤ b)]
    (i : IdemT p a) (j : IdemT p b) (f : U → U),
    LowerQ (t.law c).q (res p) f →
    ∀ ρ : Icc a b → Icc a b, (∀ z, (ρ z).val = min b (f z.val)) →
    ∀ v w, (pairing (segQ (t.law c) c i j) ρ v).val =
      pairing (t.law c).q f (segExtend v) ∧ segExtend (v ⊓ w) = segExtend v ⊓ segExtend w

theorem prove_claim_97 : claim_97 := by
  intro p t c a b _ i j f h ρ e v w
  refine ⟨seg_pair_eq (t.law c) c i j h e v,funext fun x => ?_⟩
  rw [Pi.inf_apply,segExtend,segExtend,segExtend]
  split
  · exact (inf_idem _).symm
  rfl

def claim_98 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) f, FlatQ (t.law c).q (res p) f →
   ∀ x, ¬ IdemT p x → x ≤ f ⊤ →
     fixAt p x ≤ f (floorT p x) ∧
     (∀ z, floorT p x ≤ z → z ≤ fixAt p x →
       min (fixAt p x) (f z) = min (fixAt p x) (res p z (min (fixAt p x) (f ⊤)))) ∧
     x ≤ min (fixAt p x) (f ⊤)

theorem prove_claim_98 : claim_98 := by
  intro p t c f h x _ v
  let l := t.law c
  refine ⟨(flat_atleast l c h v).trans (low_anti l h.low (floor_spec t c x).2),
    fun z _ b => ?_,le_min (le_fix t c x) v⟩
  rcases le_total (fixAt p x) (f ⊤) with u|u
  · rw [min_eq_left u,l.rtop.mpr b,min_eq_left le_top,
      min_eq_left (u.trans (low_anti l h.low le_top))]
  rw [min_eq_right u]
  exact le_antisymm (min_le_min_left _ (flat_bound l h.low _))
    (le_min (min_le_left _ _)
      ((min_le_min_right _ (fix_mono t c v)).trans (flat_cap l c h le_rfl _)))

def claim_99 : Prop :=
  ∀ (p : Op), Tri p → Cont p → ∀ x, ¬ IdemT p x → ∀ b, b < x →
    ∃ z, x < z ∧ z < fixAt p x ∧ res p z b < x

theorem prove_claim_99 : claim_99 := by
  intro p t c x n b u
  have i := (non_id t c n).2
  have := nhdsLT_neBot_of_exists_lt ⟨x,i⟩
  have g : Continuous (fun y => p y x) := c.comp (continuous_id.prodMk continuous_const)
  have j : b < p (fixAt p x) x := u.trans_eq (fix_mul t c x).symm
  obtain ⟨z,a,m,w⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_gt_nhds i).filter_mono nhdsWithin_le_nhds).and
      (g.continuousWithinAt.tendsto.eventually (eventually_gt_nhds j) :
        ∀ᶠ y in 𝓝[<] (fixAt p x), b < p y x))).exists
  exact ⟨z,m,a,lt_of_not_ge fun h => w.not_ge ((t.law c).gc.mp h)⟩

def claim_100 : Prop :=
  ∀ (p : Op), Tri p → Cont p → ∀ x, ¬ IdemT p x →
    (∀ z, ⊥ < z → z < floorT p x → dIdeal p x z = fixAt p x) ∧
    ∀ z, fixAt p x < z → dIdeal p x z = x

theorem prove_claim_100 : claim_100 := by
  intro p t c x n
  obtain ⟨i,j⟩ := non_id t c n
  let l := t.law c
  have a := bot_lt_of_lt i
  constructor
  · intro z u v
    rw [d_pos l c a u,l.rtop.mpr (v.trans i).le,min_eq_left le_top]
  intro z h
  rw [d_pos l c a ((a.trans j).trans h),
    idem_below_res l c (fix_idem t c x) h.le j,min_eq_right j.le]

def claim_101 : Prop :=
  ∀ (p : Op), Tri p → Cont p → ∀ x, ¬ IdemT p x → ⊥ < floorT p x →
    LukaOn p (floorT p x) (fixAt p x) →
    res p (fixAt p x) (floorT p x) < res p x (floorT p x) ∧
    ∀ (t : Tri p) (c : Cont p), incQ (t.law c).q (dIdeal p x) (dIdeal p (floorT p x)) ≤
       res p (fixAt p x) (floorT p x)

theorem prove_claim_101 : claim_101 := by
  intro p t c x n v a
  obtain ⟨i,j⟩ := non_id t c n
  constructor
  · rw [idem_below_res (t.law c) c (fix_idem t c x) le_rfl (i.trans j)]
    exact luka_boost (t.law c) a ⟨i,j⟩
  intro t' c'
  let l := t'.law c'
  have e := inc_at l.q (dIdeal p x) (dIdeal p (floorT p x)) x
  rw [d_self l c' (v.trans i),d_pos l c' v (v.trans i),fixed_eq t' c' (floor_spec t' c' x).1] at e
  exact l.gc.mpr (e.trans (min_le_left _ _))

def claim_102 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) u, UpperQ (t.law c).q (res p) u →
    (∀ x, pairing (t.law c).q (dIdeal p x) u = max (u ⊥) (min (fixAt p x) (u x))) ∧
    (ScottQ (t.law c).q (res p) u ↔ ∀ x, ⊥ < x → u x ≤ pairing (t.law c).q (dIdeal p x) u)

theorem prove_claim_102 : claim_102 := by
  intro p t c u h
  let l := t.law c
  refine ⟨d_pair l c h,fun v x _ => v.2 _ _ (d_flat l c x) (d_sup l c x),?_⟩
  intro g
  apply (scott_char l c h).mpr
  intro x a b
  have q := g x a
  rw [d_pair l c h] at q
  exact le_antisymm ((le_max_iff.mp q).resolve_right (not_le_of_gt
    ((min_le_left _ _).trans_lt b))) (upper_mono l h bot_le)

def claim_103 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p) b, IdemT p b → ⊥ < b → b < ⊤ →
    (∀ u, ScottQ (t.law c).q (flip (res p)) u → ∀ x y, b < x → b < y → u x = u y) ∧
    ¬ SepTop (SigmaQ (t.law c).q (flip (res p)))

theorem prove_claim_103 : claim_103 := by
  intro p t c b i v k
  let l := t.law c
  have z : ∀ u, ScottQ l.q (flip (res p)) u → ∀ x, b < x → u x = u ⊤ := by
    intro u h x a
    rcases roof_open l c i v h with w|w
    · exact w x
    exact right_val l c h.1 ((w x).trans (le_floor i a.le))
  refine ⟨fun _ h _ _ a j => (z _ h _ a).trans (z _ h _ j).symm,fun s => ?_⟩
  obtain ⟨x,a,j⟩ := exists_between k
  obtain ⟨u,g⟩ := s x ⊤ j.ne
  exact g (z _ u.property x a)

def includeWeight (k : Quan Q) (D : X → X → Q) (p : Pw true k D) : Pw false k D :=
  ⟨p.val,pw_low p⟩

theorem inc_fun (k : Quan Q) (D : X → X → Q) :
    QFun (pwRel true k D) (pwRel false k D) (includeWeight k D) := fun _ _ => le_rfl

theorem inc_mul (k : Quan Q) (D : X → X → Q) :
    includeWeight k D ∘ pwJoin true k D =
    pwJoin false k D ∘ pwMap false (pw_ord false k D) (inc_fun k D) ∘
      includeWeight k (pwRel true k D) := by
  funext p
  apply (pw_ord false k D).ext (pw_sep _ _ _)
  intro y
  change incQ k (mixQ k p.val Subtype.val) y.val =
    pwRel false k D (pwJoin false k D _) y
  rw [mix_inc,pwJoin_sup]
  change _ = incQ k (qPush k (pwRel false k D) (includeWeight k D) p.val) _
  rw [push_inc (pw_ord false k D) _ _ ((pw_ord false k D).lower y)]
  rfl

def claim_104 : Prop :=
  ∀ {R U V : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (e : V → V → R)
    (u : QOrd k d) (v : QOrd k e) (f : U → V) (w : QFun d e f),
    Function.Injective (includeWeight k d) ∧
    (∀ p q, pwRel false k d (includeWeight k d p) (includeWeight k d q) = pwRel true k d p q) ∧
    includeWeight k e ∘ pwMap true v w = pwMap false v w ∘ includeWeight k d ∧
    includeWeight k d ∘ pwYon true u = pwYon false u ∧
    includeWeight k d ∘ pwJoin true k d =
      pwJoin false k d ∘ pwMap false (pw_ord false k d) (inc_fun k d) ∘
        includeWeight k (pwRel true k d)

theorem prove_claim_104 : claim_104 :=
  fun k d _ _ _ _ _ => ⟨fun _ _ h => Subtype.ext (congrArg (fun p : Pw false k d => p.val) h),
    fun _ _ => rfl,rfl,rfl,inc_mul k d⟩

def claim_105 : Prop :=
  ∀ {R : Type} [CompleteLattice R] (k : Quan R),
    let u : Opens (Sier k) := ⟨id,sier_id k⟩
    (∀ p : Pt (Sier k).mod, ∀ v : Opens (Sier k), p.val v = v.val (p.val u)) ∧
    (∀ p q : Pt (Sier k).mod, p.val u = q.val u → p = q) ∧
    (QFrameLaw k → ∀ f, (Sier k).isO f ↔ ShapeQ k f)

theorem prove_claim_105 : claim_105 := by
  intro R _ k u
  have e : ∀ p : Pt (Sier k).mod, ∀ v : Opens (Sier k), p.val v = v.val (p.val u) := by
    intro p v
    obtain ⟨a,h,_⟩ := sier_sober k p
    rw [h v,h u]
    rfl
  refine ⟨e,fun p q h => Subtype.ext (funext fun v => by rw [e p v,e q v,h]),?_⟩
  intro g f
  refine ⟨fun h => ?_,prove_claim_33 k g.integral f⟩
  rw [frame_sier g] at h
  have a : ScottQ k k.r f := h
  refine ⟨f ⊤,f ⊥,⊤,fun x => ?_⟩
  rw [inf_top_eq,g _ _]
  exact (a.eq k.ord (frameW_flat g x) ((frame_approx g).sup x)).trans (frameW_pair g x a.1)

def claim_106 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (t : QTop k U),
    Sober t → ∀ u : Opens t, ∀ p : Pt t.mod,
      (⨆ x : {x // t.eta x = p}, u.val x.val) = hatQ t.mod u p

theorem prove_claim_106 : claim_106 := by
  intro R U _ k t h u p
  obtain ⟨a,rfl⟩ := ((sober_iff t).mp h).2 p
  refine le_antisymm (iSup_le fun i => ?_) (le_iSup (fun j : {x // t.eta x = t.eta a} => u.val j.val)
    ⟨a,rfl⟩)
  exact (congrFun (congrArg Subtype.val i.property) u).le

noncomputable def raisedLuka : Op := fun x y => max (min midU (min x y)) (luka x y)

theorem raised_lo (x y : U) (h : x ≤ midU) : raisedLuka x y = min x y := by
  rw [raisedLuka,min_eq_right ((min_le_left _ _).trans h),max_eq_left
    (le_min (luka_tri.fst _ _) (luka_tri.snd _ _))]

theorem raised_hi {x y : U} (a : midU ≤ x) (b : midU ≤ y) :
    raisedLuka x y = max midU (luka x y) := by
  rw [raisedLuka,min_eq_left (le_min a b)]

theorem raised_pre : PreT raisedLuka := by
  refine ⟨fun x => ?_,fun x y => ?_,fun h v => max_le_max (min_le_min le_rfl
    (min_le_min h v)) (luka_tri.mono h v)⟩
  · rw [raisedLuka,luka_tri.one,max_eq_right ((min_le_right _ _).trans (min_le_left _ _))]
  rw [raisedLuka,raisedLuka,min_comm x y,luka_tri.comm]

theorem raised_small {x y z : U} (a : x ≤ midU) :
    raisedLuka (raisedLuka x y) z = raisedLuka x (raisedLuka y z) := by
  rw [raised_lo _ _ a,raised_lo _ _ ((min_le_left _ _).trans a),raised_lo _ _ a,min_assoc]
  apply le_antisymm
  · apply le_min (min_le_left _ _)
    exact le_trans (min_le_min_right _ a) (le_max_left _ _)
  exact min_le_min le_rfl (le_min (raised_pre.fst _ _) (raised_pre.snd _ _))

theorem raised_big {x y z : U} (a : midU ≤ x) (b : midU ≤ y) (j : midU ≤ z) :
    raisedLuka (raisedLuka x y) z = max midU (luka (luka x y) z) := by
  rw [raised_hi a b,raised_hi (le_max_left _ _) j]
  rcases le_total midU (luka x y) with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,max_eq_left (luka_tri.fst _ _),max_eq_left ((luka_tri.fst _ _).trans h)]

theorem raised_tri : Tri raisedLuka := by
  refine ⟨raised_pre,fun x y z => ?_⟩
  rcases le_total x midU with a|a
  · exact raised_small a
  rcases le_total z midU with c|c
  · rw [raised_pre.comm _ z,raised_pre.comm x (raisedLuka y z),raised_pre.comm y z,
      raised_pre.comm x y,raised_small c]
  rcases le_total y midU with b|b
  · rw [raised_pre.comm x y,raised_small b,raised_pre.comm x (raisedLuka y z),
      raised_small b,raised_pre.comm z x]
  rw [raised_big a b c,raised_pre.comm x (raisedLuka y z),raised_big b c a,
    luka_tri.assoc,luka_tri.comm x]

theorem raised_ct : Cont raisedLuka :=
  (continuous_const.min (continuous_fst.min continuous_snd)).max luka_cont

theorem raised_mid : IdemT raisedLuka midU :=
  (raised_lo _ _ le_rfl).trans (min_self _)

theorem raised_34 : raisedLuka threeF threeF = midU := by
  apply Subtype.ext
  change max (min (1/2 : ℝ) (min (3/4) (3/4))) (max 0 (3/4+3/4-1)) = (1:ℝ)/2
  norm_num

theorem raised_gap : ¬ ProductBlocks raisedLuka := by
  intro h
  have u : midU < threeF := show (1:ℝ)/2 < 3/4 by norm_num
  have z := id_res (raised_tri.law raised_ct) raised_ct h raised_mid mid_pos16 u
  exact u.not_ge (((raised_tri.law raised_ct).gc.mpr raised_34.le).trans z)

def claim_107 : Prop :=
  ∃ k : Quan U, k.e = ⊤ ∧ Cont k.m ∧ ¬ FDomain k k.r

theorem prove_claim_107 : claim_107 :=
  ⟨(raised_tri.law raised_ct).q,rfl,raised_ct,fun h =>
    raised_gap ((prove_claim_12 _ raised_tri raised_ct).mp h)⟩

def claim_108 : Prop :=
  ∃ k : Quan U, k.e = ⊤ ∧ Cont k.m ∧ Sober (Sier k) ∧ SepTop (Sier k) ∧
    (∀ {V H : Type} (t : QTop k V) (s : QTop k H) (i : V → H), Function.Injective i →
     ContQ t s i → (∀ u, t.isO u → ∃ v, s.isO v ∧ v ∘ i = u) →
     ∀ f, ContQ t (Sier k) f → ∃ g, ContQ s (Sier k) g ∧ g ∘ i = f) ∧
    Sier k ≠ SigmaQ k (omegaQ (Sier k))

theorem prove_claim_108 : claim_108 := by
  let k := (prod_tri.law prod_cont).q
  refine ⟨k,rfl,prod_cont,sier_sober k,(sep_iff _).mpr ((sober_iff _).mp (sier_sober k)).1,
    fun _ _ _ => prove_claim_31 k _ _ _,?_⟩
  intro h
  have q := (prove_claim_18 _ prod_tri prod_cont).mp h
  exact prod_block.gap _ mid_pos16 mid_lt16 (by unfold IdemT; rw [q,min_self])

def SupPres {V H : Type} [CompleteLattice V] [CompleteLattice H] (f : V → H) : Prop :=
  ∀ {I : Type} (p : I → V), f (⨆ i, p i) = ⨆ i, f (p i)

def BiSup {V H J : Type} [CompleteLattice V] [CompleteLattice H] [CompleteLattice J]
    (f : V → H → J) : Prop := (∀ x, SupPres (f x)) ∧ ∀ y, SupPres (fun x => f x y)

def TensorCut {V H : Type} [CompleteLattice V] [CompleteLattice H] (p : V → H → Prop) : Prop :=
  (∀ x {I : Type} (v : I → H), p x (⨆ i, v i) ↔ ∀ i, p x (v i)) ∧
  (∀ y {I : Type} (v : I → V), p (⨆ i, v i) y ↔ ∀ i, p (v i) y)

abbrev SupTensor (V H : Type) [CompleteLattice V] [CompleteLattice H] :=
  {p : V → H → Prop // TensorCut p}

variable {V₁ V₂ V₃ : Type} [CompleteLattice V₁] [CompleteLattice V₂] [CompleteLattice V₃]

def tensorInf (s : Set (SupTensor V₁ V₂)) : SupTensor V₁ V₂ := by
  refine ⟨fun x y => ∀ p : s, p.val.val x y,?_,?_⟩
  · intro x I v
    exact ⟨fun u i p => (p.val.property.1 x v).mp (u p) i,
      fun u p => (p.val.property.1 x v).mpr (fun i => u i p)⟩
  intro y I v
  exact ⟨fun u i p => (p.val.property.2 y v).mp (u p) i,
    fun u p => (p.val.property.2 y v).mpr (fun i => u i p)⟩

noncomputable abbrev tensorLat (V H : Type) [CompleteLattice V] [CompleteLattice H] :
    CompleteLattice (SupTensor V H) := by
  let _ : InfSet (SupTensor V H) := ⟨tensorInf⟩
  apply completeLatticeOfInf
  intro s
  exact ⟨fun u h _ _ g => g ⟨u,h⟩,fun _ h x y t p => h p.property x y t⟩

def pureT (x : V₁) (y : V₂) : SupTensor V₁ V₂ :=
  tensorInf {p : SupTensor V₁ V₂ | p.val x y}

theorem pure_le (x : V₁) (y : V₂) (s : SupTensor V₁ V₂) : pureT x y ≤ s ↔ s.val x y :=
  ⟨fun h => h x y (fun p => p.property),fun h _ _ u => u ⟨s,h⟩⟩

theorem pure_bi (V H : Type) [CompleteLattice V] [CompleteLattice H] :
    let _ := tensorLat V H
    BiSup (pureT (V₁ := V) (V₂ := H)) := by
  let _ := tensorLat V H
  constructor
  · intro x I p
    apply eq_of_forall_ge_iff
    intro s
    simp only [pure_le,iSup_le_iff]
    exact s.property.1 _ _
  intro y I p
  apply eq_of_forall_ge_iff
  intro s
  simp only [pure_le,iSup_le_iff]
  exact s.property.2 _ _

def cutT {f : V₁ → V₂ → V₃} (h : BiSup f) (z : V₃) : SupTensor V₁ V₂ :=
  ⟨fun x y => f x y ≤ z,fun x _ p => by simp only [h.1 x p,iSup_le_iff],
   fun y _ p => by simp only [show f (⨆ i, p i) y = ⨆ i, f (p i) y from h.2 y p,iSup_le_iff]⟩

noncomputable def evalT (f : V₁ → V₂ → V₃) (s : SupTensor V₁ V₂) : V₃ :=
  ⨆ w : {w : V₁ × V₂ // s.val w.1 w.2}, f w.val.1 w.val.2

theorem evalT_le {f : V₁ → V₂ → V₃} (h : BiSup f) (s : SupTensor V₁ V₂) (z : V₃) :
    evalT f s ≤ z ↔ s ≤ cutT h z :=
  ⟨fun u x y a => (le_iSup (fun w : {w : V₁ × V₂ // s.val w.1 w.2} =>
      f w.val.1 w.val.2) ⟨(x,y),a⟩).trans u,
   fun u => iSup_le fun w => u w.val.1 w.val.2 w.property⟩

theorem evalT_apply {f : V₁ → V₂ → V₃} (h : BiSup f) (x : V₁) (y : V₂) :
    evalT f (pureT x y) = f x y :=
  eq_of_forall_ge_iff fun z => (evalT_le h _ z).trans (pure_le _ _ _)

theorem evalT_sup {f : V₁ → V₂ → V₃} (h : BiSup f) :
    let _ := tensorLat V₁ V₂
    SupPres (evalT f) := by
  let _ := tensorLat V₁ V₂
  have g : GaloisConnection (evalT f) (cutT h) := evalT_le h
  intro _ I v
  exact g.l_iSup

theorem tensor_span (p : SupTensor V₁ V₂) :
    let _ := tensorLat V₁ V₂
    p = ⨆ w : {w : V₁ × V₂ // p.val w.1 w.2}, pureT w.val.1 w.val.2 := by
  let _ := tensorLat V₁ V₂
  refine le_antisymm (fun x y h => ?_) (iSup_le fun w => (pure_le _ _ _).mpr w.property)
  exact (pure_le x y _).mp (le_iSup (fun w : {w : V₁ × V₂ // p.val w.1 w.2} =>
    pureT w.val.1 w.val.2) ⟨(x,y),h⟩)

theorem tensor_uniq (f : V₁ → V₂ → V₃) (g : SupTensor V₁ V₂ → V₃)
    (u : let _ := tensorLat V₁ V₂; SupPres g) (w : ∀ x y, g (pureT x y) = f x y) : g = evalT f := by
  let _ := tensorLat V₁ V₂
  funext p
  exact (congrArg g (tensor_span p)).trans ((u _).trans (iSup_congr fun _ => w _ _))

abbrev SupArrow (V H : Type) [CompleteLattice V] [CompleteLattice H] := {f : V → H // SupPres f}

noncomputable def supMaps {I : Type} (u : I → SupArrow V₁ V₂) : SupArrow V₁ V₂ := by
  refine ⟨fun x => ⨆ i, (u i).val x,?_⟩
  intro J p
  change (⨆ i, (u i).val (⨆ j, p j)) = _
  simp_rw [fun i => (u i).property p]
  exact iSup_comm

noncomputable abbrev arrowLat (V H : Type) [CompleteLattice V] [CompleteLattice H] :
    CompleteLattice (SupArrow V H) := by
  let _ : SupSet (SupArrow V H) := ⟨fun s => supMaps (fun i : s => i.val)⟩
  apply completeLatticeOfSup
  intro s
  exact ⟨fun v h x => le_iSup (fun i : s => i.val.val x) ⟨v,h⟩,
    fun _ h x => iSup_le fun i => h i.property x⟩

theorem maps_eval {I : Type} (u : I → SupArrow V₁ V₂) (x : V₁) :
    let _ := arrowLat V₁ V₂
    (⨆ i, u i).val x = ⨆ i, (u i).val x := by
  let _ := arrowLat V₁ V₂
  have z : (⨆ i, u i) ≤ supMaps u := iSup_le fun i y => le_iSup (fun j => (u j).val y) i
  exact le_antisymm (z x) (iSup_le fun i => le_iSup u i x)

theorem tensor_curry (f : V₁ → V₂ → V₃) :
    let _ := arrowLat V₂ V₃
    BiSup f ↔ ∃ g : V₁ → SupArrow V₂ V₃, SupPres g ∧ ∀ x, (g x).val = f x := by
  let _ := arrowLat V₂ V₃
  constructor
  · intro h
    refine ⟨fun x => ⟨f x,h.1 x⟩,?_,fun _ => rfl⟩
    intro I p
    apply Subtype.ext
    funext x
    rw [maps_eval]
    exact h.2 x p
  rintro ⟨g,h,e⟩
  refine ⟨fun x => e x ▸ (g x).property,?_⟩
  intro y I p
  change f _ y = _
  simp_rw [← e _,h p,maps_eval]

def claim_109 : Prop :=
  ∀ {R H J : Type} [CompleteLattice R] [CompleteLattice H] [CompleteLattice J],
   let _ := tensorLat R H
   let _ := arrowLat H J
   BiSup (pureT (V₁ := R) (V₂ := H)) ∧
   ∀ f : R → H → J,
    (BiSup f ↔ BiSup (flip f)) ∧
    (BiSup f ↔ ∃ g : R → SupArrow H J, SupPres g ∧ ∀ x, (g x).val = f x) ∧
    (BiSup f ↔ ∃! g : SupTensor R H → J, SupPres g ∧ ∀ x y, g (pureT x y) = f x y)

theorem prove_claim_109 : claim_109 := by
  intro R H J _ _ _ t a
  have v := pure_bi R H
  refine ⟨v,fun f => ⟨⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩,tensor_curry f,?_⟩⟩
  constructor
  · intro h
    exact ⟨evalT f,⟨evalT_sup h,evalT_apply h⟩,fun u j => tensor_uniq f u j.1 j.2⟩
  rintro ⟨g,⟨s,e⟩,_⟩
  constructor
  · intro x I p
    simp_rw [← e _ _,v.1 x p,s _]
  intro y I p
  change f (⨆ i, p i) y = ⨆ i, f (p i) y
  simp_rw [← e _ _,show pureT (⨆ i, p i) y = ⨆ i, pureT (p i) y from v.2 y p,s _]

def claim_110 : Prop :=
  ∀ {R H : Type} [CompleteLattice R] [CompleteLattice H] (k : Quan R) (m : R → H → H),
    let _ := tensorLat R H
    (∃ a : QMod k H, a.act = m ∧ (∀ x y, a.le x y ↔ x ≤ y) ∧
      (∀ {I : Type} (p : I → H), a.join p = ⨆ i, p i)) ↔
    (∀ x, m k.e x = x) ∧ (∀ r s x, m r (m s x) = m (k.m r s) x) ∧
    (∃! g : SupTensor R H → H, SupPres g ∧ ∀ r x, g (pureT r x) = m r x)

theorem prove_claim_110 : claim_110 := by
  intro R H _ _ k m t
  rw [← (prove_claim_109.2 m).2.2]
  constructor
  · rintro ⟨a,rfl,_,v⟩
    exact ⟨a.unit,a.assoc,fun r _ p => (congrArg (a.act r) (v p).symm).trans ((a.dist r p).trans (v _)),
      fun x _ p => (a.lin p x).trans (v _)⟩
  rintro ⟨e,j,h⟩
  exact ⟨⟨(· ≤ ·),fun _ => le_rfl,le_trans,le_antisymm,iSup,fun _ _ => iSup_le_iff,
    m,e,j,fun p x => h.2 x p,fun r p => h.1 r p⟩,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩

def claim_111 : Prop :=
  ∃ k : Quan U, k.e = ⊤ ∧ Cont k.m ∧ ∃ x, k.r (k.r x ⊥) ⊥ ≠ x

theorem prove_claim_111 : claim_111 := by
  refine ⟨min_law.q,rfl,min_cont,midU,?_⟩
  change res min (res min midU ⊥) ⊥ ≠ midU
  rw [min_res (x := midU),ite_eq_right mid_pos16.not_ge,min_law.rs]
  exact mid_lt16.ne'

def claim_112 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R), QOrd k d →
    ∀ f g, LowerQ k d f → UpperQ k d g →
      pairing k f g = (⨆ x, k.m ((fun (_ : Unit) y => g y) () x) ((fun y (_ : Unit) => f y) x ()))

theorem prove_claim_112 : claim_112 :=
  fun k _ _ _ _ _ _ => iSup_congr fun _ => k.com _ _

def claim_113 : Prop :=
  ∀ {R U : Type} [CompleteLattice R] (k : Quan R) (d : U → U → R) (w : U → U → R),
    ApproxQ k d w → ∀ p a, FlatQ k d p → QS k d p a →
      (∀ x, w a x = ⨆ i, k.m (p i) (w i x)) ∧ QS k d (w a) a

theorem prove_claim_113 : claim_113 :=
  fun _ _ _ h _ _ u v => ⟨fun x => (congrFun (h.inter u v) x).symm,h.sup _⟩

theorem arch_block (l : Law P) (h : ArchT P) : Block P ⊥ ⊤ :=
  ⟨l.zero _,l.one _,bot_lt_top,fun _ x y i => (h _ i).elim x.ne' y.ne⟩

theorem r_attain (l : Law P) (c : Cont P) (h : ArchT P) {p : U → U}
    (v : FlatQ l.q (flip (res P)) p) (i : ⊥ < rightSup P p) : p (rightSup P p) = ⊤ := by
  let x := rightSup P p
  rcases eq_or_ne x ⊤ with a|a
  · change p x = _
    rw [a,r_top l v]
  apply top_unique
  by_contra! w
  obtain ⟨z,j,k⟩ := exists_between w
  have q := (arch_block l h).decrease l.toTri c i k
  have := nhdsGT_neBot_of_exists_gt (a := x) ⟨⊤,lt_top_iff_ne_top.mpr a⟩
  have g : Continuous (P z) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,u,r⟩ := (eventually_mem_nhdsWithin.and
    (g.continuousWithinAt.tendsto.eventually (eventually_lt_nhds q) :
      ∀ᶠ y in 𝓝[>] x, P z y < x)).exists
  have b : P (p y) (res P y x) ≤ p x := (right_upper.mp v.low) y x
  rw [r_above l c h v u,l.unit] at b
  exact j.not_ge ((l.adj.mpr r.le).trans b)

theorem r_yon {p : U → U} (l : Law P) (h : FlatQ l.q (flip (res P)) p)
    (a : p (rightSup P p) = ⊤) : p = yo (flip (res P)) (rightSup P p) := by
  apply le_antisymm ((right_qs l p).ub l.q.ord.op)
  intro x
  have g : P (p (rightSup P p)) (res P (rightSup P p) x) ≤ p x := (right_upper.mp h.low) _ _
  rw [a,l.unit] at g
  exact g

def HasZeros (P : Op) : Prop := ∃ r s, ⊥ < r ∧ ⊥ < s ∧ P r s = ⊥

theorem nz_res0 (l : Law P) (z : ¬ HasZeros P) {x : U} (a : ⊥ < x) : res P x ⊥ = ⊥ :=
  bot_unique (le_of_not_gt fun h => z ⟨_,_,a,h,bot_unique (l.mulres _ _)⟩)

theorem zero_on_luka (l : Law P) (c : Cont P) (h : ArchT P) (z : HasZeros P) : LukaOn P ⊥ ⊤ := by
  rcases block_models l.toTri c (arch_block l h) with b|b
  · exact b
  obtain ⟨u,v,a,d,e⟩ := z
  exact False.elim ((product_nz b bot_lt_top ⟨a,le_top⟩ ⟨d,le_top⟩).ne' e)

theorem r_zero_high (l : Law P) (c : Cont P) (h : ArchT P) (z : HasZeros P) {p : U → U}
    (v : FlatQ l.q (flip (res P)) p) (i : rightSup P p = ⊥) : p ⊥ = ⊤ := by
  by_contra u
  obtain ⟨y,a,b⟩ := exists_between (lt_top_iff_ne_top.mpr u)
  have w := luka_boost l (zero_on_luka l c h z) (x := y) ⟨bot_lt_of_lt a,b⟩
  have e : P (p (res P y ⊥)) (res P (res P y ⊥) ⊥) ≤ p ⊥ := (right_upper.mp v.low) _ _
  rw [r_above l c h v (i.trans_lt w),l.unit] at e
  exact a.not_ge ((l.adj.mpr (l.mulres _ _)).trans e)

theorem r_zero_low (l : Law P) (h : ArchT P) (z : ¬ HasZeros P) {p : U → U}
    (v : FlatQ l.q (flip (res P)) p) : p ⊥ = ⊥ ∨ p ⊥ = ⊤ := by
  have u := v.flat (const_up rfl (flip (res P)) (p ⊥)) (l.q.ord.op.upper ⊥)
  have w : pairing l.q p (fun _ => p ⊥) = p ⊥ := by
    refine le_antisymm (iSup_le fun _ => l.snd _ _) (le_trans ?_ (pair_at _ _ _ ⊤))
    change p ⊥ ≤ P (p ⊤) (p ⊥)
    rw [r_top l v,l.unit]
  rw [w,pair_l l.q.ord.op v.low,inf_idem] at u
  refine h _ (le_antisymm (l.fst _ _) (u.ge.trans (iSup_le fun y => ?_)))
  change P (p y) (min (p ⊥) (res P y ⊥)) ≤ P (p ⊥) (p ⊥)
  rcases eq_or_ne y ⊥ with e|e
  · subst y
    exact l.mono le_rfl (min_le_left _ _)
  rw [nz_res0 l z (bot_lt_iff_ne_bot.mpr e),min_eq_right bot_le,l.zero']
  exact bot_le

theorem r_classifier (l : Law P) (c : Cont P) (h : ArchT P) (p : U → U) :
    FlatQ l.q (flip (res P)) p ↔
      (∃ a, p = yo (flip (res P)) a) ∨ (¬ HasZeros P ∧ p = rStep P ⊥) := by
  constructor
  · intro v
    rcases eq_or_ne (rightSup P p) ⊥ with i|i
    · by_cases z : HasZeros P
      · exact Or.inl ⟨_,r_yon l v (by rw [i]; exact r_zero_high l c h z v i)⟩
      rcases r_zero_low l h z v with q|q
      · refine Or.inr ⟨z,funext fun x => ?_⟩
        rcases eq_or_ne x ⊥ with g|g
        · subst x
          rw [q]
          exact (bot_unique (iSup_le fun (w : AboveQ ⊥) =>
            (nz_res0 l z (w.property.elim id (fun e => bot_lt_top.trans_eq e.symm))).le)).symm
        have a := bot_lt_iff_ne_bot.mpr g
        exact (r_above l c h v (i.trans_lt a)).trans (step_pos l a).symm
      exact Or.inl ⟨_,r_yon l v (by rw [i];exact q)⟩
    exact Or.inl ⟨_,r_yon l v (r_attain l c h v (bot_lt_iff_ne_bot.mpr i))⟩
  rintro (⟨a,rfl⟩|⟨_,rfl⟩)
  · exact FlatQ.rep l.q.ord.op a
  exact r_step_flat l _

theorem r0_sup (l : Law P) : rightSup P (rStep P ⊥) = ⊥ := by
  apply bot_unique
  by_contra! u
  obtain ⟨x,a,b⟩ := exists_between u
  have h : rightSup P (rStep P ⊥) ≤ res P (rStep P ⊥ x) x := iInf_le _ x
  rw [step_pos l a,l.rt] at h
  exact b.not_ge h

theorem r0_val (l : Law P) (z : ¬ HasZeros P) : rStep P ⊥ ⊥ = ⊥ :=
  bot_unique (iSup_le fun (w : AboveQ ⊥) =>
    (nz_res0 l z (w.property.elim id (fun e => bot_lt_top.trans_eq e.symm))).le)

def AreRepresentable (l : Law P) : Prop :=
  ∀ p, FlatQ l.q (flip (res P)) p → ∃ a, p = yo (flip (res P)) a

def RightYonedaAdj (l : Law P) : Prop :=
  ∀ x p, FlatQ l.q (flip (res P)) p →
    incQ l.q (yo (flip (res P)) x) p = res P (rightSup P p) x

theorem r_repr_adj (l : Law P) : AreRepresentable l ↔ RightYonedaAdj l := by
  constructor
  · intro h x p v
    obtain ⟨a,rfl⟩ := h p v
    have u : rightSup P (yo (flip (res P)) a) = a :=
      QS.unique l.q.ord.op (fun h₁ h₂ => l.q.sep h₂ h₁) (right_qs l _) (QS.rep l.q.ord.op a)
    rw [u]
    exact yon l.q.ord.op v.low x
  intro h p v
  have w := h (rightSup P p) _ v
  rw [yon (show QOrd l.q (flip (res P)) from l.q.ord.op) v.low,l.rs] at w
  exact ⟨_,r_yon l v w⟩

theorem r_repr_iff (l : Law P) (c : Cont P) (a : ArchT P) :
    AreRepresentable l ↔ HasZeros P := by
  constructor
  · intro h
    by_contra z
    have u := (r_repr_adj l).mp h ⊥ _ (r_step_flat l ⊥)
    rw [yon (show QOrd l.q (flip (res P)) from l.q.ord.op) (r_step_flat l ⊥).low,r0_sup l,r0_val l z,l.rs] at u
    exact bot_ne_top u
  exact fun z p v => ((r_classifier l c a p).mp v).resolve_right fun w => w.1 z

theorem r_cont_zero (l : Law P) (c : Cont P) (a : ArchT P) :
    ContinuousAt (Function.uncurry (res P)) (⊥,⊥) ↔ HasZeros P := by
  constructor
  · intro h
    by_contra z
    exact impl_bad l bot_lt_top (fun _ i => nz_res0 l z i) h
  intro z
  change Tendsto (Function.uncurry (res P)) (𝓝 (⊥,⊥)) (𝓝 (res P ⊥ ⊥))
  rw [l.rs]
  apply tendsto_order.mpr
  refine ⟨fun y u => ?_,fun _ v => False.elim (v.not_ge le_top)⟩
  obtain ⟨x,i,j⟩ := exists_between u
  have g := luka_boost l (zero_on_luka l c a z) (x := x) ⟨bot_lt_of_lt i,j⟩
  filter_upwards [(continuous_fst.tendsto ((⊥ : U),(⊥ : U))).eventually
    (eventually_lt_nhds g)] with w h
  exact i.trans_le (l.adj.mpr ((l.gc.mp h.le).trans bot_le))

def claim_114 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), ArchT p → RightYonedaAdj (t.law c)

theorem refute_claim_114 : ¬ claim_114 := by
  intro h
  let l := prod_tri.law prod_cont
  obtain ⟨r,s,a,b,v⟩ := (r_repr_iff l prod_cont pr_arch).mp
    ((r_repr_adj l).mpr (h _ prod_tri prod_cont pr_arch))
  exact (prod_above a b).ne' v

def claim_115 : Prop :=
  ∀ (p : Op) (t : Tri p) (c : Cont p), let l := t.law c
    ArchT p → (AreRepresentable l ↔ HasZeros p) ∧ (RightYonedaAdj l ↔ HasZeros p) ∧
    (ContinuousAt (Function.uncurry (res p)) (⊥,⊥) ↔ HasZeros p) ∧
    ∀ f, FlatQ l.q (flip (res p)) f ↔
      (∃ a, f = yo (flip (res p)) a) ∨ (¬ HasZeros p ∧ f = rStep p ⊥)

theorem prove_claim_115 : claim_115 :=
  fun _ t c a => ⟨r_repr_iff (t.law c) c a,(r_repr_adj _).symm.trans (r_repr_iff (t.law c) c a),
    r_cont_zero (t.law c) c a,r_classifier (t.law c) c a⟩

def claim_116 : Prop :=
  let k := (prod_tri.law prod_cont).q
  FlatQ k (flip (res prodU)) (rStep prodU ⊥) ∧
    QS k (flip (res prodU)) (rStep prodU ⊥) ⊥ ∧
    rStep prodU ⊥ ⊥ = ⊥ ∧ (∀ x, ⊥ < x → rStep prodU ⊥ x = ⊤) ∧
    belowQ k (flip (res prodU)) ⊥ ⊥ = ⊥ ∧
    ¬ ∃ a, rStep prodU ⊥ = yo (flip (res prodU)) a

theorem prove_claim_116 : claim_116 := by
  let l := prod_tri.law prod_cont
  have e : QS l.q (flip (res prodU)) (rStep prodU ⊥) ⊥ := by
    have j := right_qs l (rStep prodU ⊥)
    rwa [r0_sup l] at j
  refine ⟨r_step_flat l _,e,pr_origin,fun _ => step_pos l,?_,pr_norep⟩
  have h : ApproxQ l.q (flip (res prodU)) (rStep prodU) := by
    have q := r_domain l prod_cont pr_arch
    refine ⟨q.1,q.2.1,q.2.2.1,r_step_flat l,?_⟩
    intro x p y v t
    rw [t.unique q.1 q.2.1 (right_qs l p)]
    exact r_adj l prod_cont pr_arch _ v
  exact (h.below _ _).trans pr_origin

end Audit.A5556
