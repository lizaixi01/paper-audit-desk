import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5214

abbrev Reln (X : Type) := X → X → Prop
abbrev Op (X : Type) := X → X → X

structure Ps {X : Type} (R : Reln X) : Prop where
  carrier : Nonempty X
  refl : ∀ x, R x x
  anti : ∀ {x y}, R x y → R y x → x = y

structure Frame (X : Type) where
  r : Reln X
  lo : X
  hi : X
  refl : ∀ x, r x x
  anti : ∀ {x y}, r x y → r y x → x = y
  lower : ∀ x, r lo x
  upper : ∀ x, r x hi

variable {X Y : Type} {R : Reln X} {P : Frame X} {Q : Frame Y}
variable {m j F G O S T A B C : Op X} {x y z w : X}

def StrictR (R : Reln X) (x y : X) : Prop := R x y ∧ x ≠ y

def ChainR (R : Reln X) : Prop := ∀ x y, R x y ∨ R y x

def TransR (R : Reln X) : Prop := ∀ {u v w}, R u v → R v w → R u w

def flipR (R : Reln X) : Reln X := fun x y ↦ R y x

def Com (A : Op X) : Prop := ∀ x y, A x y = A y x

def Assoc (A : Op X) : Prop := ∀ x y z, A (A x y) z = A x (A y z)

def IdentityAt (A : Op X) (e : X) : Prop := ∀ x, A e x = x ∧ A x e = x

def Increasing (R : Reln X) (A : Op X) : Prop :=
  ∀ {x y u v}, R x u → R y v → R (A x y) (A u v)

def Inc (R : Reln X) (D : Reln Y) (f : X → Y) : Prop :=
  ∀ {x y}, R x y → D (f x) (f y)

structure GlbOp (R : Reln X) (m : Op X) : Prop where
  fst : ∀ x y, R (m x y) x
  snd : ∀ x y, R (m x y) y
  best : ∀ {x y z}, R z x → R z y → R z (m x y)

structure Trellis (R : Reln X) (m j : Op X) : Prop extends Ps R where
  meet : GlbOp R m
  join : GlbOp (flipR R) j

theorem Frame.ps (P : Frame X) : Ps P.r := ⟨⟨P.lo⟩,P.refl,P.anti⟩

theorem Frame.bottom (P : Frame X) (h : P.r x P.lo) : x = P.lo := P.anti h (P.lower _)

theorem Frame.top (P : Frame X) (h : P.r P.hi x) : x = P.hi := P.anti (P.upper _) h

theorem Ps.flip (h : Ps R) : Ps (flipR R) :=
  ⟨h.carrier,h.refl,fun a b ↦ h.anti b a⟩

def Frame.dual (P : Frame X) : Frame X :=
  ⟨flipR P.r,P.hi,P.lo,P.refl,fun a b ↦ P.anti b a,P.upper,P.lower⟩

def IsLatticeFor (R : Reln X) (m j : Op X) : Prop :=
  ∃ L : Lattice X, L.toLE.le = R ∧ L.inf = m ∧ L.sup = j

theorem GlbOp.absorb (h : GlbOp R m) (s : Ps R) (p : R x y) : m x y = x :=
  s.anti (h.fst x y) (h.best (s.refl _) p)

theorem GlbOp.com (h : GlbOp R m) (s : Ps R) : Com m :=
  fun x y ↦ s.anti (h.best (h.snd x y) (h.fst x y)) (h.best (h.snd y x) (h.fst y x))

theorem GlbOp.transAssoc (h : GlbOp R m) (s : Ps R) : TransR R ↔ Assoc m := by
  constructor
  · intro t x y z
    apply s.anti
    · exact h.best (t (h.fst _ _) (h.fst _ _))
        (h.best (t (h.fst _ _) (h.snd _ _)) (h.snd _ _))
    · exact h.best (h.best (h.fst _ _) (t (h.snd _ _) (h.fst _ _)))
        (t (h.snd _ _) (h.snd _ _))
  · intro a x y z p q
    have v := a x y z
    rw [h.absorb s p,h.absorb s q,h.absorb s p] at v
    exact v ▸ h.snd x z

theorem Trellis.asLattice (h : Trellis R m j) (t : TransR R) : IsLatticeFor R m j := by
  let L : Lattice X := {
    le := R
    le_refl := h.refl
    le_trans := fun _ _ _ ↦ t
    le_antisymm := fun _ _ ↦ h.anti
    inf := m
    inf_le_left := h.meet.fst
    inf_le_right := h.meet.snd
    le_inf := fun _ _ _ ↦ h.meet.best
    sup := j
    le_sup_left := h.join.fst
    le_sup_right := h.join.snd
    sup_le := fun _ _ _ ↦ h.join.best }
  exact ⟨L,rfl,rfl,rfl⟩

def claim_1 : Prop :=
  ∀ (X : Type) (R : Reln X) (m j : Op X), Trellis R m j →
    (TransR R ↔ Assoc m) ∧ (TransR R ↔ Assoc j) ∧ (TransR R ↔ IsLatticeFor R m j)

theorem prove_claim_1 : claim_1 := by
  intro X R m j h
  have f : TransR R ↔ TransR (flipR R) :=
    ⟨fun t _ _ _ a b ↦ t b a,fun t _ _ _ a b ↦ t b a⟩
  refine ⟨h.meet.transAssoc h.toPs,f.trans (h.join.transAssoc h.toPs.flip),h.asLattice,?_⟩
  rintro ⟨L,rfl,_,_⟩ x y z
  exact L.le_trans x y z

structure Over (P : Frame X) (O : Op X) : Prop where
  symm : Com O
  zero : ∀ x y, O x y = P.lo ↔ x = P.lo ∨ y = P.lo
  one : ∀ x y, O x y = P.hi ↔ x = P.hi ∧ y = P.hi
  mono : Increasing P.r O

structure Grouping (P : Frame X) (G : Op X) : Prop where
  symm : Com G
  zero : ∀ x y, G x y = P.lo ↔ x = P.lo ∧ y = P.lo
  one : ∀ x y, G x y = P.hi ↔ x = P.hi ∨ y = P.hi
  mono : Increasing P.r G

theorem Over.dual (h : Over P O) : Grouping P.dual O :=
  ⟨h.symm,h.one,h.zero,fun p q ↦ h.mono p q⟩

theorem Grouping.dual (h : Grouping P G) : Over P.dual G :=
  ⟨h.symm,h.one,h.zero,fun p q ↦ h.mono p q⟩

theorem overFromDual (h : Grouping P.dual G) : Over P G := h.dual

theorem groupFromDual (h : Over P.dual O) : Grouping P O := h.dual

theorem Over.leftZero (h : Over P O) (x : X) : O P.lo x = P.lo :=
  (h.zero _ _).mpr (.inl rfl)

theorem Over.topPair (h : Over P O) : O P.hi P.hi = P.hi :=
  (h.one _ _).mpr ⟨rfl,rfl⟩

theorem Over.nonzero (h : Over P O) (u : x ≠ P.lo) (v : y ≠ P.lo) : O x y ≠ P.lo :=
  fun z ↦ ((h.zero _ _).mp z).elim u v

theorem Frame.separate (P : Frame X) (u : x ≠ P.lo) : P.lo ≠ P.hi := by
  intro p
  have h := P.upper x
  rw [←p] at h
  exact u (P.bottom h)

noncomputable def plainOver (P : Frame X) (c : X) : Op X := by
  classical
  exact fun x y ↦ if x = P.lo ∨ y = P.lo then P.lo else
    if x = P.hi ∧ y = P.hi then P.hi else c

noncomputable def plainGroup (P : Frame X) (c : X) : Op X := by
  classical
  exact fun x y ↦ if x = P.lo ∧ y = P.lo then P.lo else
    if x = P.hi ∨ y = P.hi then P.hi else c

theorem plainValid {c : X} (u : c ≠ P.lo) (v : c ≠ P.hi) : Over P (plainOver P c) := by
  have d := P.separate u
  constructor
  · intro x y
    unfold plainOver
    grind
  · intro x y
    unfold plainOver
    grind
  · intro x y
    unfold plainOver
    grind
  · intro x y a b p q
    have w : a = P.lo → x = P.lo := fun e ↦ P.bottom (e ▸ p)
    have z : b = P.lo → y = P.lo := fun e ↦ P.bottom (e ▸ q)
    have w' : x = P.hi → a = P.hi := fun e ↦ P.top (e ▸ p)
    have z' : y = P.hi → b = P.hi := fun e ↦ P.top (e ▸ q)
    unfold plainOver
    split
    · exact P.lower _
    split
    · split_ifs <;> grind [Frame.refl]
    split
    · grind
    split
    · exact P.upper _
    · exact P.refl _

def claim_2 : Prop :=
  ∀ (X : Type) (P : Frame X) (c : X), c ≠ P.lo → c ≠ P.hi →
    Over P (plainOver P c) ∧ Grouping P (plainGroup P c)

theorem prove_claim_2 : claim_2 := by
  intro X P c u v
  have d := P.separate u
  have e : plainGroup P c = plainOver P.dual c := by
    funext x y
    unfold plainGroup plainOver Frame.dual
    dsimp only
    grind
  rw [e]
  exact ⟨plainValid u v,groupFromDual (plainValid v u)⟩

structure Negation (P : Frame X) (N : X → X) : Prop where
  rev : ∀ {x y}, P.r x y → P.r (N y) (N x)
  zero : N P.lo = P.hi
  one : N P.hi = P.lo
  inv : Function.Involutive N

def deMorgan (N : X → X) (A : Op X) : Op X := fun x y ↦ N (A (N x) (N y))

theorem Negation.dual {N : X → X} (h : Negation P N) : Negation P.dual N :=
  ⟨fun p ↦ h.rev p,h.one,h.zero,h.inv⟩

theorem Negation.transform {N : X → X} (h : Negation P N) (k : Over P O) :
    Grouping P (deMorgan N O) := by
  have z : ∀ x, N x = P.lo ↔ x = P.hi := fun x ↦ by
    calc
      N x = P.lo ↔ N x = N P.hi := by rw [h.one]
      _ ↔ x = P.hi := h.inv.injective.eq_iff
  have t : ∀ x, N x = P.hi ↔ x = P.lo := fun x ↦ by
    calc
      N x = P.hi ↔ N x = N P.lo := by rw [h.zero]
      _ ↔ x = P.lo := h.inv.injective.eq_iff
  refine ⟨fun x y ↦ congrArg N (k.symm (N x) (N y)),?_,?_,fun u v ↦ h.rev (k.mono (h.rev u) (h.rev v))⟩
  · intro x y
    unfold deMorgan
    rw [z,k.one,t,t]
  · intro x y
    unfold deMorgan
    rw [t,k.zero,z,z]

def claim_3 : Prop :=
  ∀ (X : Type) (P : Frame X) (N : X → X), Negation P N →
    (∀ O, Over P O → Grouping P (deMorgan N O)) ∧
    (∀ G, Grouping P G → Over P (deMorgan N G))

theorem prove_claim_3 : claim_3 :=
  fun _ _ _ h ↦ ⟨fun _ k ↦ h.transform k,fun _ k ↦ overFromDual (h.dual.transform k.dual)⟩

abbrev PathR (R : Reln X) := Relation.ReflTransGen R

def Mutual (R : Reln X) (x y : X) := PathR R x y ∧ PathR R y x

def components (R : Reln X) : Setoid X :=
  ⟨Mutual R,fun _ ↦ ⟨.refl,.refl⟩,fun h ↦ ⟨h.2,h.1⟩,
    fun a b ↦ ⟨a.1.trans b.1,b.2.trans a.2⟩⟩

abbrev Classes (R : Reln X) := Quotient (components R)

def cls (R : Reln X) (x : X) : Classes R := Quotient.mk (components R) x

theorem cls_eq : cls R x = cls R y ↔ Mutual R x y := ⟨Quotient.exact,Quotient.sound (s := components R)⟩

def claim_4 : Prop :=
  ∀ (X : Type) (R : Reln X) (F : Op X), Ps R → Increasing R F →
    ∀ x x' y y', PathR R x x' → PathR R y y' → PathR R (F x y) (F x' y')

theorem prove_claim_4 : claim_4 := by
  intro X R F h k x u y v p q
  have l : PathR R (F x y) (F u y) :=
    Relation.ReflTransGen.lift (fun z ↦ F z y) (fun _ _ z ↦ k z (h.refl y)) _ _ p
  have r : PathR R (F u y) (F u v) :=
    Relation.ReflTransGen.lift (F u) (fun _ _ z ↦ k (h.refl u) z) _ _ q
  exact l.trans r

theorem preserveMutual (h : Ps R) (k : Increasing R F) {x' y' : X}
    (a : Mutual R x x') (b : Mutual R y y') : Mutual R (F x y) (F x' y') :=
  ⟨prove_claim_4 _ _ _ h k _ _ _ _ a.1 b.1,prove_claim_4 _ _ _ h k _ _ _ _ a.2 b.2⟩

def classRel (R : Reln X) : Reln (Classes R) :=
  Quotient.lift₂ (PathR R) (by
    intro x y x' y' a b
    change Mutual R x x' at a
    change Mutual R y y' at b
    exact propext ⟨fun p ↦ a.2.trans (p.trans b.1),fun p ↦ a.1.trans (p.trans b.2)⟩)

def classOp (h : Ps R) (k : Increasing R F) : Op (Classes R) :=
  Quotient.lift₂ (fun x y ↦ cls R (F x y))
    (fun _ _ _ _ a b ↦ cls_eq.mpr (preserveMutual h k a b))

theorem classPs (h : Ps R) : Ps (classRel R) := by
  refine ⟨h.carrier.map (cls R),?_,?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ a => exact Relation.ReflTransGen.refl
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b => exact fun p q ↦ cls_eq.mpr ⟨p,q⟩

theorem classTrans (R : Reln X) : TransR (classRel R) := by
  intro a b c
  induction a,b,c using Quotient.inductionOn₃ with
  | _ x y z => exact fun p q ↦ Relation.ReflTransGen.trans p q

theorem classMono (h : Ps R) (k : Increasing R F) :
    Increasing (classRel R) (classOp h k) := by
  intro a b c d
  induction a,b using Quotient.inductionOn₂ with
  | _ x y =>
    induction c,d using Quotient.inductionOn₂ with
    | _ u v => exact prove_claim_4 _ _ _ h k x u y v

def claim_5 : Prop :=
  ∀ (X : Type) (R : Reln X) (F : Op X) (h : Ps R) (k : Increasing R F),
    (∀ x x' y y', Mutual R x x' → Mutual R y y' → Mutual R (F x y) (F x' y')) ∧
    (∀ x y, classOp h k (cls R x) (cls R y) = cls R (F x y)) ∧
    Increasing (classRel R) (classOp h k) ∧
    (∀ x y, classRel R (cls R x) (cls R y) ↔ PathR R x y) ∧
    Ps (classRel R) ∧ TransR (classRel R)

theorem prove_claim_5 : claim_5 :=
  fun _ R _ h k ↦ ⟨fun _ _ _ _ ↦ preserveMutual h k,fun _ _ ↦ rfl,classMono h k,
    fun _ _ ↦ Iff.rfl,classPs h,classTrans R⟩

def classFrame (P : Frame X) : Frame (Classes P.r) where
  r := classRel P.r
  lo := cls P.r P.lo
  hi := cls P.r P.hi
  refl := (classPs P.ps).refl
  anti := (classPs P.ps).anti
  lower := by
    intro x
    induction x using Quotient.inductionOn with
    | _ z => exact Relation.ReflTransGen.single (P.lower z)
  upper := by
    intro x
    induction x using Quotient.inductionOn with
    | _ z => exact Relation.ReflTransGen.single (P.upper z)

theorem Frame.pathBottom (P : Frame X) (p : PathR P.r x P.lo) : x = P.lo := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head k _ ih => exact P.bottom (ih ▸ k)

theorem Frame.pathTop (P : Frame X) (p : PathR P.r P.hi x) : x = P.hi := by
  induction p with
  | refl => rfl
  | tail _ k ih => exact P.top (ih ▸ k)

theorem cls_lo (P : Frame X) (x : X) : cls P.r x = cls P.r P.lo ↔ x = P.lo :=
  ⟨fun h ↦ P.pathBottom (cls_eq.mp h).1,congrArg _⟩

theorem cls_hi (P : Frame X) (x : X) : cls P.r x = cls P.r P.hi ↔ x = P.hi :=
  ⟨fun h ↦ P.pathTop (cls_eq.mp h).2,congrArg _⟩

def claim_6 : Prop :=
  ∀ (X : Type) (P : Frame X) (O : Op X) (h : Over P O),
    TransR (classFrame P).r ∧
    (∀ x y, classOp P.ps h.mono (cls P.r x) (cls P.r y) = cls P.r (O x y)) ∧
    Over (classFrame P) (classOp P.ps h.mono)

theorem prove_claim_6 : claim_6 := by
  intro X P O h
  refine ⟨classTrans _,fun _ _ ↦ rfl,?_,?_,?_,classMono P.ps h.mono⟩
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b => exact congrArg (cls P.r) (h.symm a b)
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b =>
      change cls P.r (O a b) = cls P.r P.lo ↔ cls P.r a = cls P.r P.lo ∨ cls P.r b = cls P.r P.lo
      rw [cls_lo,cls_lo,cls_lo,h.zero]
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b =>
      change cls P.r (O a b) = cls P.r P.hi ↔ cls P.r a = cls P.r P.hi ∧ cls P.r b = cls P.r P.hi
      rw [cls_hi,cls_hi,cls_hi,h.one]

structure NormOp (P : Frame X) (T : Op X) : Prop where
  mono : Increasing P.r T
  symm : Com T
  assoc : Assoc T
  ident : IdentityAt T P.hi

abbrev CoNormOp (P : Frame X) (S : Op X) := NormOp P.dual S

def PositiveT (P : Frame X) (T : Op X) : Prop := ∀ x y, T x y = P.lo ↔ x = P.lo ∨ y = P.lo

def PositiveS (P : Frame X) (S : Op X) : Prop := ∀ x y, S x y = P.hi ↔ x = P.hi ∨ y = P.hi

theorem NormOp.below (h : NormOp P T) (x y : X) : P.r (T x y) x ∧ P.r (T x y) y := by
  have a := h.mono (P.refl x) (P.upper y)
  have b := h.mono (P.upper x) (P.refl y)
  rw [(h.ident x).2] at a
  rw [(h.ident y).1] at b
  exact ⟨a,b⟩

theorem NormOp.zero (h : NormOp P T) (x : X) : T x P.lo = P.lo :=
  P.bottom (h.below x P.lo).2

theorem NormOp.one (h : NormOp P T) (x y : X) : T x y = P.hi ↔ x = P.hi ∧ y = P.hi := by
  constructor
  · intro u
    obtain ⟨p,q⟩ := h.below x y
    rw [u] at p q
    exact ⟨P.top p,P.top q⟩
  · rintro ⟨rfl,rfl⟩
    exact (h.ident _).2

theorem NormOp.over (h : NormOp P T) (v : PositiveT P T) : Over P T :=
  ⟨h.symm,v,h.one,h.mono⟩

def extendS (P : Frame X) (S : Op X) : {n : ℕ} → (Fin n → X) → X
  | 0, _ => P.lo
  | n+1, v => S (extendS P S (fun i : Fin n ↦ v i.castSucc)) (v (Fin.last n))

theorem sumZero (h : CoNormOp P S) {n : ℕ} (v : Fin n → X) :
    extendS P S v = P.lo ↔ ∀ i, v i = P.lo := by
  induction n with
  | zero => simp [extendS]
  | succ n ih =>
    rw [extendS,Fin.forall_fin_succ']
    have p : ∀ a b, S a b = P.lo ↔ a = P.lo ∧ b = P.lo := h.one
    rw [p,ih]

theorem sumOne (h : CoNormOp P S) (k : PositiveS P S) {n : ℕ} (hn : 1 ≤ n) (v : Fin n → X) :
    extendS P S v = P.hi ↔ ∃ i, v i = P.hi := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [extendS,Fin.exists_iff_castSucc]
    cases n with
    | zero =>
      change S P.lo (v (Fin.last 0)) = P.hi ↔ _
      have l : S P.lo (v (Fin.last 0)) = v (Fin.last 0) := (h.ident _).1
      rw [l]
      simp
    | succ n =>
      rw [k,ih (by omega),or_comm]

theorem sumMono (h : CoNormOp P S) {n : ℕ} (u v : Fin n → X)
    (p : ∀ i, P.r (u i) (v i)) : P.r (extendS P S u) (extendS P S v) := by
  induction n with
  | zero => exact P.refl _
  | succ n ih =>
    rw [extendS,extendS]
    have inc : Increasing P.r S := fun a b ↦ h.mono a b
    exact inc (ih _ _ (fun i ↦ p i.castSucc)) (p _)

def claim_7 : Prop :=
  ∀ (X : Type) (P : Frame X) (S : Op X), CoNormOp P S →
    ∀ (n : ℕ), 2 ≤ n → ∀ v : Fin n → X,
      (extendS P S v = P.lo ↔ ∀ i, v i = P.lo) ∧
      (PositiveS P S → (extendS P S v = P.hi ↔ ∃ i, v i = P.hi))

theorem prove_claim_7 : claim_7 :=
  fun _ _ _ h _ hn v ↦ ⟨sumZero h v,fun k ↦ sumOne h k (by omega) v⟩

def weighted (P : Frame X) (S T : Op X) {n : ℕ} (w : Fin n → X) (O : Fin n → Op X) : Op X :=
  fun x y ↦ extendS P S (fun i ↦ T (w i) (O i x y))

def claim_8 : Prop :=
  ∀ (X : Type) (P : Frame X) (T S : Op X), NormOp P T → CoNormOp P S → PositiveS P S →
    ∀ (n : ℕ), 2 ≤ n → ∀ (O : Fin n → Op X) (w : Fin n → X),
      (∀ i, Over P (O i)) → extendS P S w = P.hi → Over P (weighted P S T w O)

theorem prove_claim_8 : claim_8 := by
  intro X P T S h k p n hn O w q u
  obtain ⟨i,hi⟩ := (sumOne k p (by omega) w).mp u
  constructor
  · intro x y
    unfold weighted
    exact congrArg (extendS P S) (funext fun j ↦ congrArg (T (w j)) ((q j).symm x y))
  · intro x y
    unfold weighted
    rw [sumZero k]
    constructor
    · intro z
      have g := z i
      rw [hi,(h.ident _).1] at g
      exact ((q i).zero _ _).mp g
    · intro z j
      rw [((q j).zero _ _).mpr z,h.zero]
  · intro x y
    unfold weighted
    rw [sumOne k p (by omega)]
    constructor
    · rintro ⟨j,z⟩
      exact ((q j).one x y).mp (((h.one _ _).mp z).2)
    · intro z
      exact ⟨i,(h.one _ _).mpr ⟨hi,((q i).one x y).mpr z⟩⟩
  · intro x y a b r s
    exact sumMono k _ _ fun j ↦ h.mono (P.refl _) ((q j).mono r s)

structure Faithful (P : Frame X) (Q : Frame Y) (f : X → Y) : Prop where
  mono : Inc P.r Q.r f
  zero : ∀ x, f x = Q.lo ↔ x = P.lo
  one : ∀ x, f x = Q.hi ↔ x = P.hi

def transfer (d : X → Y) (g : Y → X) (O : Op Y) : Op X := fun x y ↦ g (O (d x) (d y))

theorem transferOver {d : X → Y} {g : Y → X} {O : Op Y} (h : Faithful P Q d)
    (k : Faithful Q P g) (u : Over Q O) : Over P (transfer d g O) := by
  refine ⟨fun x y ↦ congrArg g (u.symm _ _),?_,?_,fun p q ↦ k.mono (u.mono (h.mono p) (h.mono q))⟩
  · intro x y
    unfold transfer
    rw [k.zero,u.zero,h.zero,h.zero]
  · intro x y
    unfold transfer
    rw [k.one,u.one,h.one,h.one]

theorem mapOver {f : X → X} (h : Faithful P P f) (k : Over P O) :
    Over P (fun x y ↦ f (O x y)) :=
  transferOver (d := id) (P := P) ⟨fun a ↦ a,fun _ ↦ Iff.rfl,fun _ ↦ Iff.rfl⟩ h k

def Automorph (P : Frame X) (r : X ≃ X) : Prop :=
  ∀ x y, P.r x y ↔ P.r (r x) (r y)

def conjugateOp (r : X ≃ X) (O : Op X) : Op X := transfer r r.symm O

theorem Automorph.left {r : X ≃ X} (h : Automorph P r) : r P.lo = P.lo :=
  P.bottom (by simpa only [Equiv.apply_symm_apply] using (h _ _).mp (P.lower (r.symm P.lo)))

theorem Automorph.right {r : X ≃ X} (h : Automorph P r) : r P.hi = P.hi :=
  P.top (by simpa only [Equiv.apply_symm_apply] using (h _ _).mp (P.upper (r.symm P.hi)))

theorem Automorph.invert {r : X ≃ X} (h : Automorph P r) : Automorph P r.symm := by
  intro x y
  simpa only [Equiv.apply_symm_apply] using (h (r.symm x) (r.symm y)).symm

theorem Automorph.faith {r : X ≃ X} (h : Automorph P r) : Faithful P P r := by
  refine ⟨fun a ↦ (h _ _).mp a,?_,?_⟩
  · intro x
    exact (iff_of_eq (congrArg (fun y ↦ r x = y) h.left.symm)).trans r.injective.eq_iff
  · intro x
    exact (iff_of_eq (congrArg (fun y ↦ r x = y) h.right.symm)).trans r.injective.eq_iff

def claim_9 : Prop :=
  ∀ (X : Type) (P : Frame X) (r : X ≃ X) (O : Op X),
    Automorph P r → Over P O → Over P (conjugateOp r O)

theorem prove_claim_9 : claim_9 :=
  fun _ _ _ _ h k ↦ transferOver h.faith h.invert.faith k

def claim_10 : Prop :=
  ∀ (X : Type) (P : Frame X) (T : Op X) (r : X ≃ X) (f : X → X),
    NormOp P T → PositiveT P T → Automorph P r → Faithful P P f →
    Over P (fun x y ↦ f (r.symm (T (r x) (r y))))

theorem prove_claim_10 : claim_10 :=
  fun _ _ _ _ _ h k u v ↦ mapOver v (prove_claim_9 _ _ _ _ u (h.over k))

def Migrates (A B C : Op X) : Prop := ∀ t x y, A (B t x) y = A x (C t y)

def Factors (A B : Op X) (f : X → X) : Prop := ∀ x y, A x y = f (B x y)

theorem Factors.moves {f : X → X} (h : Factors A B f) (c : Com B) (a : Assoc B) :
    Migrates A B B := by
  intro t x y
  rw [h,h,c t x,a]

theorem Migrates.factors {e : X} (h : Migrates A B B) (k : IdentityAt B e) :
    Factors A B (A e) := by
  intro x y
  have p := h x e y
  rw [(k x).2] at p
  exact p

theorem Factors.unique {e : X} {f : X → X} (h : Factors A B f) (k : IdentityAt B e) :
    f = A e := by
  funext x
  have p := h e x
  rw [(k x).1] at p
  exact p.symm

def claim_11 : Prop :=
  ∀ (X : Type) (_P : Frame X) (A B : Op X) (e : X), Com A → Com B → Assoc B → IdentityAt B e →
    (Migrates A B B ↔ ∀ x y, A x y = A e (B x y)) ∧
    (Migrates A B B ↔ ∃ f : X → X, Factors A B f) ∧
    (Migrates A B B → Factors A B (A e))

theorem prove_claim_11 : claim_11 := by
  intro X P A B e _ c a k
  exact ⟨⟨fun h ↦ h.factors k,fun h ↦ Factors.moves h c a⟩,
    ⟨fun h ↦ ⟨_,h.factors k⟩,fun ⟨_,h⟩ ↦ h.moves c a⟩,fun h ↦ h.factors k⟩

theorem Over.row (h : Over P O) : Faithful P P (O P.hi) := by
  refine ⟨fun p ↦ h.mono (P.refl _) p,?_,?_⟩
  · intro x
    rw [h.zero]
    refine ⟨?_,Or.inr⟩
    rintro (a | a)
    · exact P.bottom (a ▸ P.upper x)
    · exact a
  · intro x
    rw [h.one]
    exact ⟨And.right,fun p ↦ ⟨rfl,p⟩⟩

def claim_12 : Prop :=
  ∀ (X : Type) (P : Frame X) (T O : Op X), NormOp P T →
    ((Over P O ∧ Migrates O T T) ↔
      PositiveT P T ∧ ∃ f, Faithful P P f ∧ Factors O T f) ∧
    (Over P O ∧ Migrates O T T →
      (∃! f, Faithful P P f ∧ Factors O T f) ∧
      ∀ f, Faithful P P f → Factors O T f → ∀ x, f x = O P.hi x)

theorem prove_claim_12 : claim_12 := by
  intro X P T O k
  constructor
  · constructor
    · rintro ⟨h,m⟩
      have f := m.factors k.ident
      refine ⟨?_,O P.hi,h.row,f⟩
      intro x y
      exact (h.row.zero (T x y)).symm.trans (by rw [← f x y,h.zero])
    · rintro ⟨p,f,u,v⟩
      refine ⟨?_,v.moves k.symm k.assoc⟩
      have e : O = fun x y ↦ f (T x y) := funext fun x ↦ funext (v x)
      rw [e]
      exact mapOver u (k.over p)
  · rintro ⟨h,m⟩
    refine ⟨⟨O P.hi,⟨h.row,m.factors k.ident⟩,fun _ z ↦ z.2.unique k.ident⟩,?_⟩
    intro f _ v x
    exact congrFun (v.unique k.ident) x

def Homog (A B C : Op X) : Prop := ∀ t x y, A (B t x) (B t y) = C t (A x y)

def claim_13 : Prop :=
  ∀ (X : Type) (_P : Frame X) (A B C : Op X) (e : X), IdentityAt B e → Homog A B C →
    (∀ x, A x x = C x (A e e)) ∧ (∀ x y, A x y = C e (A x y))

theorem prove_claim_13 : claim_13 := by
  intro X P A B C e k h
  constructor
  · intro x
    simpa only [(k x).2] using h x e e
  · intro x y
    simpa only [(k x).1,(k y).1] using h e x y

def claim_14 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j O B C : Op X), Trellis P.r m j → Over P O →
    IdentityAt B P.hi → Homog O B C → ∀ x, O x x = C x P.hi

theorem prove_claim_14 : claim_14 := by
  intro X P m j O B C _ h k v x
  rw [(prove_claim_13 X P O B C _ k v).1,h.topPair]

def claim_15 : Prop :=
  ∀ (X : Type) (P : Frame X) (T S B C : Op X), NormOp P T → CoNormOp P S → PositiveS P S →
    ∀ (n : ℕ), 2 ≤ n → ∀ (O : Fin n → Op X) (w : Fin n → X),
      (∀ i, Over P (O i)) → (∀ i, Homog (O i) B C) → extendS P S w = P.hi →
      (∀ t z i, T (w i) (C t z) = C t (T (w i) z)) →
      (∀ t (z : Fin n → X), extendS P S (fun i ↦ C t (z i)) = C t (extendS P S z)) →
      Homog (weighted P S T w O) B C

theorem prove_claim_15 : claim_15 := by
  intro X P T S B C _ _ _ n _ O w _ h _ p q t x y
  unfold weighted
  rw [← q]
  apply congrArg (extendS P S)
  funext i
  rw [h i,p]

def claim_16 : Prop :=
  ∀ (X : Type) (P : Frame X) (O B C : Op X) (r : X ≃ X),
    Over P O → Automorph P r → Homog O B C →
    Homog (conjugateOp r O) (conjugateOp r B) (conjugateOp r C)

theorem prove_claim_16 : claim_16 := by
  intro X P O B C r _ _ h t x y
  simp only [conjugateOp,transfer,Equiv.apply_symm_apply]
  rw [h]

def opPow (P : Frame X) (A : Op X) (x : X) : ℕ → X
  | 0 => P.hi
  | 1 => x
  | n+2 => A (opPow P A x (n+1)) x

def powerHom (P : Frame X) (A F : Op X) (k : ℕ) : Prop :=
  ∀ t x y, A (F t x) (F t y) = F (opPow P F t k) (A x y)

def claim_17 : Prop :=
  ∀ (X : Type) (P : Frame X) (T : Op X), NormOp P T → PositiveT P T →
    Over P T ∧ powerHom P T T 2

theorem prove_claim_17 : claim_17 := by
  intro X P T h p
  refine ⟨h.over p,?_⟩
  intro t x y
  change T (T t x) (T t y) = T (T t t) (T x y)
  rw [h.assoc,← h.assoc x t y,h.symm x t,h.assoc t x y,h.assoc]

def IdemOp (O : Op X) : Prop := ∀ x, O x x = x

theorem idemMeet (s : Trellis P.r m j) (h : Over P O) (a : IdemOp O) (b : IdentityAt O P.hi) :
    O = m := by
  funext x y
  apply P.anti
  · apply s.meet.best
    · have u := h.mono (P.refl x) (P.upper y)
      rwa [(b _).2] at u
    · have u := h.mono (P.upper x) (P.refl y)
      rwa [(b _).1] at u
  · have u := h.mono (s.meet.fst x y) (s.meet.snd x y)
    rwa [a] at u

theorem GlbOp.monoTrans (h : GlbOp R m) (s : Ps R) (k : Increasing R m) : TransR R := by
  intro x y z p q
  have u := k (s.refl x) q
  rw [h.absorb s p] at u
  have v := s.anti (h.fst x z) u
  exact v ▸ h.snd x z

def claim_18 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j O : Op X), Trellis P.r m j → Over P O →
    IdemOp O → IdentityAt O P.hi → O = m ∧ IsLatticeFor P.r m j

theorem prove_claim_18 : claim_18 := by
  intro X P m j O s h a b
  obtain rfl := idemMeet s h a b
  exact ⟨rfl,s.asLattice (s.meet.monoTrans P.ps h.mono)⟩

def CancelLaw (P : Frame X) (O : Op X) : Prop :=
  ∀ x y z, O x y = O x z → x = P.lo ∨ y = z

def StrictOp (P : Frame X) (O : Op X) : Prop :=
  ∀ x y z, x ≠ P.lo → StrictR P.r y z → StrictR P.r (O x y) (O x z)

def claim_19 : Prop :=
  ∀ (X : Type) (P : Frame X) (O : Op X), Over P O →
    (CancelLaw P O ↔ ∀ x, x ≠ P.lo → Function.Injective (O x)) ∧
    (CancelLaw P O → StrictOp P O) ∧
    ((∀ x, x ≠ P.lo → Function.Injective (O x)) → StrictOp P O)

theorem prove_claim_19 : claim_19 := by
  intro X P O h
  have c : CancelLaw P O ↔ ∀ x, x ≠ P.lo → Function.Injective (O x) := by
    constructor
    · exact fun k x u y z p ↦ (k x y z p).resolve_left u
    · intro k x y z p
      exact or_iff_not_imp_left.mpr fun u ↦ k x u p
  have a : (∀ x, x ≠ P.lo → Function.Injective (O x)) → StrictOp P O :=
    fun k x _ _ u v ↦ ⟨h.mono (P.refl _) v.1,fun e ↦ v.2 (k x u e)⟩
  exact ⟨c,fun k ↦ a (c.mp k),a⟩

def Inside (P : Frame X) (x : X) : Prop := x ≠ P.lo ∧ x ≠ P.hi

theorem Frame.hasMiddle [Fintype X] (P : Frame X) (h : 2 < Fintype.card X) :
    ∃ x, Inside P x := by
  by_contra! g
  let f : Bool → X := fun b ↦ if b then P.lo else P.hi
  have k : Function.Surjective f := by
    intro x
    by_cases z : x = P.lo
    · exact ⟨true,z.symm⟩
    · have w : x = P.hi := by_contra fun p ↦ g x ⟨z,p⟩
      exact ⟨false,w.symm⟩
  have t := Fintype.card_le_of_surjective f k
  rw [Fintype.card_bool] at t
  exact h.not_ge t

def claim_20 : Prop :=
  ∀ (X : Type) [Fintype X] (P : Frame X), 2 < Fintype.card X →
    ∀ O, Over P O → ¬ CancelLaw P O

theorem prove_claim_20 : claim_20 := by
  intro X inst P g O h p
  obtain ⟨x,hx⟩ := P.hasMiddle g
  have k := (prove_claim_19 _ _ _ h).1.mp p x hx.1
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective k P.hi
  exact hx.2 (((h.one x y).mp hy).1)

def claim_21 : Prop :=
  ∀ (X : Type) (P : Frame X) (O : Op X), (∀ x y, x ≠ y → P.r x y ∨ P.r y x) →
    Over P O → (CancelLaw P O ↔ StrictOp P O)

theorem prove_claim_21 : claim_21 := by
  intro X P O cmp h
  refine ⟨(prove_claim_19 _ _ _ h).2.1,?_⟩
  intro k x y z p
  refine or_iff_not_imp_left.mpr fun u ↦ ?_
  by_contra w
  rcases cmp y z w with l | l
  · exact (k x y z u ⟨l,w⟩).2 p
  · exact (k x z y u ⟨l,Ne.symm w⟩).2 p.symm

abbrev Five := Fin 5

def fiveR (x y : Five) : Prop :=
  x = y ∨ x = 0 ∨ y = 4 ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1)

def five : Frame Five where
  r := fiveR
  lo := 0
  hi := 4
  refl := fun _ ↦ Or.inl rfl
  anti := by unfold fiveR; grind
  lower := fun _ ↦ .inr (.inl rfl)
  upper := fun _ ↦ .inr (.inr (.inl rfl))

theorem fiveTotal : ChainR five.r := by
  change ∀ x y : Five, fiveR x y ∨ fiveR y x
  unfold fiveR
  decide +kernel

def claim_22 : Prop := ∀ O, Over five O → ¬ StrictOp five O

theorem prove_claim_22 : claim_22 := by
  intro O h k
  exact prove_claim_20 Five five (by decide) _ h
    ((prove_claim_21 _ _ _ (fun x y _ ↦ fiveTotal x y) h).mpr k)

def ArchOp (P : Frame X) (O : Op X) : Prop :=
  ∀ x y, Inside P x → Inside P y → ∃ n : ℕ, 1 ≤ n ∧ StrictR P.r (opPow P O x n) y

def LimitOp (P : Frame X) (O : Op X) : Prop :=
  ∀ x y, Inside P x → y ≠ P.lo →
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n → StrictR P.r (opPow P O x n) y

def claim_23 : Prop :=
  ∀ (X : Type) (P : Frame X) (O : Op X), Over P O → LimitOp P O → ArchOp P O

theorem prove_claim_23 : claim_23 := by
  intro X P O _ h x y hx hy
  obtain ⟨n,hn,p⟩ := h x y hx hy.1
  exact ⟨n,by omega,p n le_rfl⟩

theorem opPow_step (P : Frame X) (O : Op X) (x : X) {n : ℕ} (h : 1 ≤ n) :
    opPow P O x (n+1) = O (opPow P O x n) x := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem Over.noRise (h : Over P O) (t : TransR P.r) (k : ArchOp P O) (u : Inside P x) :
    ¬ P.r x (O x x) := by
  intro l
  have v : ∀ n : ℕ, 1 ≤ n → P.r x (opPow P O x n) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact P.refl _
    | succ n hn ih =>
      rw [opPow_step _ _ _ hn]
      exact t l (h.mono ih (P.refl x))
  obtain ⟨n,hn,p,q⟩ := k x x u u
  exact q (P.anti p (v n hn))

theorem Over.fall (h : Over P O) (t : TransR P.r) (c : ChainR P.r) (k : ArchOp P O)
    (u : Inside P x) : StrictR P.r (O x x) x := by
  have d := h.noRise t k u
  exact ⟨(c _ _).resolve_right d,fun e ↦ d (e.symm ▸ P.refl x)⟩

theorem Over.downStep (h : Over P O) (a : P.r (O x x) x) {n : ℕ} (hn : 1 ≤ n) :
    P.r (opPow P O x (n+1)) (opPow P O x n) := by
  induction n,hn using Nat.le_induction with
  | base => exact a
  | succ n hn ih =>
    rw [opPow_step _ _ _ (Nat.le_succ_of_le hn),opPow_step _ _ _ hn]
    rw [opPow_step _ _ _ hn] at ih
    exact h.mono ih (P.refl x)

theorem Over.down (h : Over P O) (t : TransR P.r) (a : P.r (O x x) x)
    {n m : ℕ} (hn : 1 ≤ n) (km : n ≤ m) : P.r (opPow P O x m) (opPow P O x n) := by
  induction m,km using Nat.le_induction with
  | base => exact P.refl _
  | succ m hm ih => exact t (h.downStep a (hn.trans hm)) ih

theorem Frame.beforeStrict (P : Frame X) (t : TransR P.r) (a : P.r x y) (b : StrictR P.r y z) :
    StrictR P.r x z := by
  refine ⟨t a b.1,?_⟩
  rintro rfl
  exact b.2 (P.anti b.1 a)

def claim_24 : Prop :=
  ∀ (X : Type) (P : Frame X) (O : Op X), Over P O → ArchOp P O →
    TransR P.r → ChainR P.r → LimitOp P O

theorem prove_claim_24 : claim_24 := by
  intro X P O h k t c x y hx hy
  have d := (h.fall t c k hx).1
  by_cases z : y = P.hi
  · subst y
    refine ⟨2,le_rfl,fun n hn ↦ ?_⟩
    exact P.beforeStrict t (h.down t d (n := 1) le_rfl (by omega)) ⟨P.upper x,hx.2⟩
  · obtain ⟨m,hm,v⟩ := k x y hx ⟨hy,z⟩
    refine ⟨max 2 m,le_max_left _ _,fun n hn ↦ ?_⟩
    exact P.beforeStrict t (h.down t d hm ((le_max_right _ _).trans hn)) v

theorem opPow_idem (P : Frame X) (h : O x x = x) {n : ℕ} (hn : 1 ≤ n) :
    opPow P O x n = x := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [opPow_step _ _ _ hn,ih,h]

def claim_25 : Prop :=
  ∀ (X : Type) (P : Frame X) (O : Op X), Over P O → ArchOp P O →
    ∀ x, O x x = x ↔ x = P.lo ∨ x = P.hi

theorem prove_claim_25 : claim_25 := by
  intro X P O h k x
  constructor
  · intro p
    by_contra! g
    have u : Inside P x := g
    obtain ⟨n,hn,_,q⟩ := k x x u u
    exact q (opPow_idem P p hn)
  · rintro (rfl|rfl)
    · exact h.leftZero _
    · exact h.topPair

theorem Over.powNZ (h : Over P O) (u : x ≠ P.lo) {n : ℕ} (hn : 1 ≤ n) :
    opPow P O x n ≠ P.lo := by
  induction n,hn using Nat.le_induction with
  | base => exact u
  | succ n hn ih =>
    rw [opPow_step _ _ _ hn]
    exact h.nonzero ih u

def claim_26 : Prop :=
  ∀ (X : Type) [Fintype X] (P : Frame X), 2 < Fintype.card X →
    ∀ O, Over P O → ¬ LimitOp P O

theorem prove_claim_26 : claim_26 := by
  intro X inst P g O h k
  obtain ⟨x,hx⟩ := P.hasMiddle g
  have v : ∀ y, ∃ N : ℕ, 2 ≤ N ∧
      (y ≠ P.lo → ∀ n, N ≤ n → StrictR P.r (opPow P O x n) y) := by
    intro y
    by_cases z : y = P.lo
    · exact ⟨2,le_rfl,fun p ↦ (p z).elim⟩
    obtain ⟨N,hn,r⟩ := k x y hx z
    exact ⟨N,hn,fun _ ↦ r⟩
  choose n hn using v
  let M := Finset.univ.sup n
  have b : ∀ y, n y ≤ M := fun y ↦ Finset.le_sup (Finset.mem_univ y)
  have l := ((hn x).1.trans (b x))
  let z := opPow P O x M
  have nz : z ≠ P.lo := h.powNZ hx.1 (by omega)
  exact ((hn z).2 nz M (b z)).2 rfl

def claim_27 : Prop :=
  ∀ (X Y : Type) (P : Frame X) (Q : Frame Y) (d : X → Y) (g : Y → X) (O : Op Y),
    Faithful P Q d → Faithful Q P g → Over Q O → Over P (transfer d g O)

theorem prove_claim_27 : claim_27 := fun _ _ _ _ _ _ _ ↦ transferOver

structure Adj (P : Frame X) (Q : Frame Y) (g : Y → X) (d : X → Y) : Prop where
  upD : Inc P.r Q.r d
  upG : Inc Q.r P.r g
  adj : ∀ x y, Q.r y (d x) ↔ P.r (g y) x

structure GoodAdj (P : Frame X) (Q : Frame Y) (g : Y → X) (d : X → Y) : Prop
    extends Adj P Q g d where
  surj : Function.Surjective d
  noLo : ∀ x, x ≠ P.lo → d x ≠ Q.lo
  noHi : ∀ x, x ≠ P.hi → d x ≠ Q.hi

variable {g : Y → X} {d : X → Y}

theorem GoodAdj.retract (h : GoodAdj P Q g d) (y : Y) : d (g y) = y := by
  obtain ⟨x,rfl⟩ := h.surj y
  exact Q.anti (h.upD ((h.adj _ _).mp (Q.refl _))) ((h.adj _ _).mpr (P.refl _))

theorem GoodAdj.embed (h : GoodAdj P Q g d) : Function.Injective g :=
  Function.LeftInverse.injective h.retract

theorem GoodAdj.first (h : GoodAdj P Q g d) : Faithful P Q d := by
  refine ⟨h.upD,?_,?_⟩
  · intro x
    refine ⟨fun p ↦ by_contra fun u ↦ h.noLo x u p,?_⟩
    rintro rfl
    obtain ⟨a,z⟩ := h.surj Q.lo
    have l := h.upD (P.lower a)
    rw [z] at l
    exact Q.bottom l
  · intro x
    refine ⟨fun p ↦ by_contra fun u ↦ h.noHi x u p,?_⟩
    rintro rfl
    obtain ⟨a,z⟩ := h.surj Q.hi
    have l := h.upD (P.upper a)
    rw [z] at l
    exact Q.top l

theorem GoodAdj.second (h : GoodAdj P Q g d) : Faithful Q P g := by
  refine ⟨h.upG,?_,?_⟩
  · intro y
    rw [← h.first.zero (g y),h.retract]
  · intro y
    rw [← h.first.one (g y),h.retract]

def claim_28 : Prop :=
  ∀ (X Y : Type) (P : Frame X) (Q : Frame Y) (d : X → Y) (g : Y → X),
    GoodAdj P Q g d → d ∘ g = id ∧ Function.Injective g ∧ Faithful P Q d ∧ Faithful Q P g

theorem prove_claim_28 : claim_28 :=
  fun _ _ _ _ _ _ h ↦ ⟨funext h.retract,h.embed,h.first,h.second⟩

def claim_29 : Prop :=
  ∀ (X Y : Type) (P : Frame X) (Q : Frame Y) (d : X → Y) (g : Y → X) (O : Op Y),
    GoodAdj P Q g d → Over Q O →
    Over P (transfer d g O) ∧ Function.Injective g ∧
    (∀ u v, transfer d g O (g u) (g v) = g (O u v)) ∧
    (∀ x y, d (transfer d g O x y) = O (d x) (d y))

theorem prove_claim_29 : claim_29 := by
  intro X Y P Q d g O h k
  refine ⟨transferOver h.first h.second k,h.embed,?_,?_⟩
  · intro u v
    unfold transfer
    rw [h.retract,h.retract]
  · exact fun x y ↦ h.retract (O (d x) (d y))

def PosetOver (P : Frame X) (O : Op X) : Prop :=
  Com O ∧ (∀ x y, O x y = P.lo ↔ x = P.lo ∨ y = P.lo) ∧
  (∀ x y, O x y = P.hi ↔ x = P.hi ∧ y = P.hi) ∧
  ∀ x y z, P.r y z → P.r (O x y) (O x z)

theorem posetOverIff (t : TransR P.r) : PosetOver P O ↔ Over P O := by
  refine ⟨?_,fun h ↦ ⟨h.symm,h.zero,h.one,fun x _ _ l ↦ h.mono (P.refl x) l⟩⟩
  rintro ⟨c,z,o,b⟩
  refine ⟨c,z,o,?_⟩
  intro x y a d r s
  have p := b y x a r
  rw [c y x,c y a] at p
  exact t p (b a y d s)

def claim_30 : Prop :=
  ∀ (X Y : Type) (P : Frame X) (Q : Frame Y) (d : X → Y) (g : Y → X) (O : Op Y),
    TransR Q.r → GoodAdj P Q g d → PosetOver Q O → Over P (transfer d g O)

theorem prove_claim_30 : claim_30 :=
  fun _ _ _ _ _ _ _ t h k ↦ transferOver h.first h.second ((posetOverIff t).mp k)

def ClosedOp (D : Set X) (m : Op X) : Prop :=
  ∀ {x y}, x ∈ D → y ∈ D → m x y ∈ D

def Subtrellis (D : Set X) (m j : Op X) : Prop :=
  D.Nonempty ∧ ClosedOp D m ∧ ClosedOp D j

def subOp {D : Set X} (h : ClosedOp D m) : Op D :=
  fun x y ↦ ⟨m x y,h x.property y.property⟩

def subRel (R : Reln X) (D : Set X) : Reln D := fun x y ↦ R x y

def subFrame (P : Frame X) (D : Set X) (u : P.lo ∈ D) (v : P.hi ∈ D) : Frame D where
  r := subRel P.r D
  lo := ⟨P.lo,u⟩
  hi := ⟨P.hi,v⟩
  refl := fun _ ↦ P.refl _
  anti := fun a b ↦ Subtype.ext (P.anti a b)
  lower := fun _ ↦ P.lower _
  upper := fun _ ↦ P.upper _

theorem Trellis.restrict {D : Set X} (h : Trellis R m j) (k : Subtrellis D m j) :
    Trellis (subRel R D) (subOp k.2.1) (subOp k.2.2) :=
  ⟨⟨k.1.to_subtype,fun _ ↦ h.refl _,fun a b ↦ Subtype.ext (h.anti a b)⟩,
    ⟨fun _ _ ↦ h.meet.fst _ _,fun _ _ ↦ h.meet.snd _ _,fun a b ↦ h.meet.best a b⟩,
    ⟨fun _ _ ↦ h.join.fst _ _,fun _ _ ↦ h.join.snd _ _,fun a b ↦ h.join.best a b⟩⟩

theorem inclusionFaithful {D : Set X} {u : P.lo ∈ D} {v : P.hi ∈ D} :
    Faithful (subFrame P D u v) P Subtype.val :=
  ⟨fun p ↦ p,fun _ ↦ ⟨fun p ↦ Subtype.ext p,fun p ↦ congrArg Subtype.val p⟩,fun _ ↦ ⟨fun p ↦ Subtype.ext p,fun p ↦ congrArg Subtype.val p⟩⟩

def FixesSet {D : Set X} (r : X → D) : Prop := ∀ x : D, r x = x

def claim_31 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X) (D : Set X) (u : P.lo ∈ D) (v : P.hi ∈ D)
    (r : X → D) (O : Op D), Trellis P.r m j → Subtrellis D m j →
    Faithful P (subFrame P D u v) r → FixesSet r → Over (subFrame P D u v) O →
    Over P (transfer r Subtype.val O) ∧ ∀ x y : D, transfer r Subtype.val O x y = (O x y : X)

theorem prove_claim_31 : claim_31 := by
  intro X P m j D u v r O _ _ h k a
  refine ⟨transferOver h inclusionFaithful a,?_⟩
  intro x y
  unfold transfer
  rw [k x,k y]

structure InteriorOp (P : Frame X) (m : Op X) (I : X → X) : Prop where
  below : ∀ x, P.r (I x) x
  fixes : ∀ x, I (I x) = I x
  meet : ∀ x y, I (m x y) = m (I x) (I y)

theorem InteriorOp.increasing {I : X → X} (k : GlbOp P.r m) (h : InteriorOp P m I) :
    Inc P.r P.r I := by
  intro x y p
  have q := k.snd (I x) (I y)
  rwa [← h.meet,k.absorb P.ps p] at q

theorem InteriorOp.closed {I : X → X} (h : InteriorOp P m I) : ClosedOp (Set.range I) m := by
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨_,h.meet x y⟩

theorem InteriorOp.retraction {I : X → X} (h : InteriorOp P m I) :
    FixesSet (Set.rangeFactorization I) := by
  rintro ⟨_,x,rfl⟩
  exact Subtype.ext (h.fixes x)

def claim_32 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X) (I : X → X),
    Trellis P.r m j → InteriorOp P m I →
    ∀ (v : I P.hi = P.hi) (u : ∀ x, I x = P.lo ↔ x = P.lo),
      Subtrellis (Set.range I) m j →
      ∀ O : Op (Set.range I),
        Over (subFrame P (Set.range I) ⟨P.lo,(u _).mpr rfl⟩ ⟨P.hi,v⟩) O →
        Over P (fun x y ↦ (O (Set.rangeFactorization I x) (Set.rangeFactorization I y) : X))

theorem prove_claim_32 : claim_32 := by
  intro X P m j I t h v u c O k
  have f : Faithful P (subFrame P (Set.range I) ⟨P.lo,(u _).mpr rfl⟩ ⟨P.hi,v⟩)
      (Set.rangeFactorization I) := by
    refine ⟨h.increasing t.meet,?_,?_⟩
    · intro x
      exact ⟨fun a ↦ (u x).mp (congrArg Subtype.val a),fun a ↦ Subtype.ext ((u x).mpr a)⟩
    · intro x
      constructor
      · intro a
        have p : I x = P.hi := congrArg Subtype.val a
        have q := h.below x
        rw [p] at q
        exact P.top q
      · rintro rfl
        exact Subtype.ext v
  exact (prove_claim_31 _ _ _ _ _ _ _ _ _ t c f h.retraction k).1

def RightTrans (R : Reln X) (a : X) : Prop :=
  ∀ {x y}, R a x → R x y → R a y

def LeftTrans (R : Reln X) (a : X) : Prop :=
  ∀ {x y}, R x y → R y a → R x a

def MiddleTrans (R : Reln X) (a : X) : Prop :=
  ∀ {x y}, R x a → R a y → R x y

structure StablePoint (R : Reln X) (a : X) : Prop where
  right : RightTrans R a
  left : LeftTrans R a
  middle : MiddleTrans R a

theorem Frame.stableLo (P : Frame X) : StablePoint P.r P.lo := by
  refine ⟨fun _ _ ↦ P.lower _,?_,?_⟩
  · intro x y p q
    rwa [← P.bottom q]
  · intro x y p q
    exact P.bottom p ▸ q

theorem Frame.stableHi (P : Frame X) : StablePoint P.r P.hi := by
  refine ⟨?_,fun _ _ ↦ P.upper _,?_⟩
  · intro x y p q
    rwa [← P.top p]
  · intro x y p q
    exact P.top q ▸ p

variable {n : ℕ} {e : ℕ → X}

def Pane (P : Frame X) (e : ℕ → X) (i : ℕ) : Set X := {x | P.r (e i) x ∧ P.r x (e (i+1))}

def Band (P : Frame X) (e : ℕ → X) (i : ℕ) : Set X := {x | x ∈ Pane P e i ∧ x ≠ e i}

structure Cuts (P : Frame X) (n : ℕ) (e : ℕ → X) : Prop where
  count : 2 ≤ n
  start : e 0 = P.lo
  finish : e n = P.hi
  inside : ∀ i, 0 < i → i < n → Inside P (e i) ∧ StablePoint P.r (e i)
  step : ∀ i, i < n → StrictR P.r (e i) (e (i+1))
  cover : ∀ x, ∃ i : Fin n, x ∈ Pane P e i

theorem Cuts.stable (h : Cuts P n e) {i : ℕ} (u : i ≤ n) : StablePoint P.r (e i) := by
  rcases Nat.eq_zero_or_pos i with rfl | p
  · rw [h.start]
    exact P.stableLo
  rcases u.eq_or_lt with rfl | v
  · rw [h.finish]
    exact P.stableHi
  exact (h.inside i p v).2

theorem Cuts.chain (h : Cuts P n e) {i k : ℕ} (u : i ≤ k) (v : k ≤ n) : P.r (e i) (e k) := by
  induction k,u using Nat.le_induction with
  | base => exact P.refl _
  | succ k _ ih =>
    exact (h.stable (i := k) (by omega)).middle (ih (by omega)) (h.step k v).1

theorem Cuts.strictChain (h : Cuts P n e) {i k : ℕ} (u : i < k) (v : k ≤ n) :
    StrictR P.r (e i) (e k) := by
  refine ⟨h.chain u.le v,?_⟩
  intro z
  have r := h.chain (i := i+1) u v
  rw [← z] at r
  have p := h.step i (u.trans_le v)
  exact p.2 (P.anti p.1 r)

theorem Cuts.tip (h : Cuts P n e) (i : Fin n) : e (i.val+1) ∈ Band P e i := by
  have p := h.step i i.isLt
  exact ⟨⟨p.1,P.refl _⟩,p.2.symm⟩

theorem Cuts.next (h : Cuts P n e) {i k : Fin n} (u : i < k)
    (v : y ∈ Pane P e k) : P.r (e (i.val+1)) y :=
  (h.stable k.isLt.le).middle (h.chain (i := i.val+1) u k.isLt.le) v.1

theorem Cuts.cross (h : Cuts P n e) {i k : Fin n} (u : i < k)
    (p : x ∈ Pane P e i) (q : y ∈ Band P e k) : StrictR P.r x y := by
  have v := h.stable (i := i.val+1) i.isLt
  refine ⟨v.middle p.2 (h.next u q.1),?_⟩
  rintro rfl
  have r := v.middle p.2 (h.chain (i := i.val+1) u k.isLt.le)
  exact q.2 (P.anti r q.1.1)

theorem Cuts.nonzero (_h : Cuts P n e) {i : Fin n} (p : x ∈ Band P e i) : x ≠ P.lo := by
  rintro rfl
  exact p.2 (P.bottom p.1.1).symm

theorem Cuts.locate (h : Cuts P n e) (z : x ≠ P.lo) : ∃ i : Fin n, x ∈ Band P e i := by
  obtain ⟨⟨i,hi⟩,hx⟩ := h.cover x
  by_cases p : x = e i
  · subst x
    cases i with
    | zero => exact (z h.start).elim
    | succ i => exact ⟨⟨i,by omega⟩,h.tip ⟨i,by omega⟩⟩
  · exact ⟨⟨i,hi⟩,hx,p⟩

theorem Cuts.unique (h : Cuts P n e) {i k : Fin n} (p : x ∈ Band P e i) (q : x ∈ Band P e k) :
    i = k := by
  rcases lt_trichotomy i k with u | u | u
  · exact ((h.cross u p.1 q).2 rfl).elim
  · exact u
  · exact ((h.cross u q.1 p).2 rfl).elim

theorem Cuts.sort (h : Cuts P n e) {i k : Fin n} (p : x ∈ Band P e i) (q : y ∈ Band P e k)
    (u : P.r x y) : i ≤ k := by
  by_contra! a
  have v := h.cross a q.1 p
  exact v.2 (P.anti v.1 u)

def Cuts.block (h : Cuts P n e) (i : Fin n) : Frame (Pane P e i) where
  r := subRel P.r (Pane P e i)
  lo := ⟨e i,P.refl _,(h.step i i.isLt).1⟩
  hi := ⟨e (i.val+1),(h.tip i).1⟩
  refl := fun _ ↦ P.refl _
  anti := fun a b ↦ Subtype.ext (P.anti a b)
  lower := fun x ↦ x.property.1
  upper := fun x ↦ x.property.2

theorem Cuts.closed (h : Cuts P n e) (s : Trellis P.r m j) (i : Fin n) :
    Subtrellis (Pane P e i) m j := by
  refine ⟨⟨_,(h.tip i).1⟩,?_,?_⟩
  · intro x y a b
    exact ⟨s.meet.best a.1 b.1,(h.stable (i := i.val+1) i.isLt).left (s.meet.fst x y) a.2⟩
  · intro x y a b
    exact ⟨(h.stable i.isLt.le).right a.1 (s.join.fst x y),s.join.best a.2 b.2⟩

def claim_33 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X) (n : ℕ) (e : ℕ → X),
    Trellis P.r m j → ∀ h : Cuts P n e,
      (∀ i : Fin n, Subtrellis (Pane P e i) m j ∧ (h.block i).lo.val = e i ∧
        (h.block i).hi.val = e (i.val+1) ∧ ∀ x ∈ Pane P e i, P.r (e i) x ∧ P.r x (e (i.val+1))) ∧
      (∀ i : Fin n, (Band P e i).Nonempty) ∧
      (∀ x, x ≠ P.lo ↔ ∃! i : Fin n, x ∈ Band P e i) ∧
      (∀ i k : Fin n, i ≠ k → Disjoint (Band P e i) (Band P e k)) ∧
      (∀ i k : Fin n, i < k → ∀ x ∈ Band P e i, ∀ y ∈ Band P e k, StrictR P.r x y)

theorem prove_claim_33 : claim_33 := by
  intro X P m j n e s h
  refine ⟨fun i ↦ ⟨h.closed s i,rfl,rfl,fun _ a ↦ a⟩,fun i ↦ ⟨_,h.tip i⟩,
    ?_,?_,fun _ _ u _ a _ b ↦ h.cross u a.1 b⟩
  · intro x
    constructor
    · intro z
      obtain ⟨i,p⟩ := h.locate z
      exact ⟨i,p,fun _ q ↦ h.unique q p⟩
    · rintro ⟨i,p,_⟩
      exact h.nonzero (i := i) p
  · intro i k u
    exact Set.disjoint_left.mpr fun _ p q ↦ u (h.unique p q)

abbrev LocalOps (P : Frame X) (e : ℕ → X) (n : ℕ) := ∀ i : Fin n, Op (Pane P e i)

def PieceValue (P : Frame X) (e : ℕ → X) (L : LocalOps P e n) (x y z : X) : Prop :=
  ((x = P.lo ∨ y = P.lo) → z = P.lo) ∧
  (∀ (i : Fin n) (p : x ∈ Band P e i) (q : y ∈ Band P e i), z = (L i ⟨x,p.1⟩ ⟨y,q.1⟩).val) ∧
  (∀ i k : Fin n, i ≠ k → x ∈ Band P e i → y ∈ Band P e k → z = e ((min i k).val+1))

def Glued (P : Frame X) (e : ℕ → X) (L : LocalOps P e n) (O : Op X) : Prop :=
  ∀ x y, PieceValue P e L x y (O x y)

variable {L : LocalOps P e n}

theorem Cuts.value (h : Cuts P n e) (L : LocalOps P e n) (x y : X) :
    ∃ z, PieceValue P e L x y z := by
  by_cases a : x = P.lo ∨ y = P.lo
  · refine ⟨P.lo,fun _ ↦ rfl,?_,?_⟩
    · intro i p q
      exact (a.elim (h.nonzero (i := i) p) (h.nonzero (i := i) q)).elim
    · intro i k _ p q
      exact (a.elim (h.nonzero (i := i) p) (h.nonzero (i := k) q)).elim
  obtain ⟨i,p⟩ := h.locate (not_or.mp a).1
  obtain ⟨k,q⟩ := h.locate (not_or.mp a).2
  by_cases u : i = k
  · subst k
    refine ⟨(L i ⟨x,p.1⟩ ⟨y,q.1⟩).val,fun b ↦ (a b).elim,?_,?_⟩
    · intro s w _
      obtain rfl := h.unique (i := i) (k := s) p w
      rfl
    · intro s t v w z
      exact (v ((h.unique (i := s) (k := i) w p).trans (h.unique (i := i) (k := t) q z))).elim
  · refine ⟨e ((min i k).val+1),fun b ↦ (a b).elim,?_,?_⟩
    · intro s w z
      exact (u ((h.unique (i := i) (k := s) p w).trans (h.unique (i := s) (k := k) z q))).elim
    · intro s t _ w z
      rw [h.unique (i := s) (k := i) w p,h.unique (i := t) (k := k) z q]

theorem Cuts.determines (h : Cuts P n e) (a : PieceValue P e L x y z)
    (b : PieceValue P e L x y w) : z = w := by
  by_cases u : x = P.lo ∨ y = P.lo
  · exact (a.1 u).trans (b.1 u).symm
  obtain ⟨i,p⟩ := h.locate (not_or.mp u).1
  obtain ⟨k,q⟩ := h.locate (not_or.mp u).2
  by_cases v : i = k
  · subst k
    exact (a.2.1 i p q).trans (b.2.1 i p q).symm
  exact (a.2.2 i k v p q).trans (b.2.2 i k v p q).symm

theorem Cuts.operation (h : Cuts P n e) (L : LocalOps P e n) :
    ∃! O, Glued P e L O := by
  choose O u using h.value L
  exact ⟨O,u,fun _ v ↦ funext fun x ↦ funext fun y ↦ h.determines (v x y) (u x y)⟩

theorem Glued.symm (u : Glued P e L O) (h : Cuts P n e) (k : ∀ i, Over (h.block i) (L i)) :
    Com O := by
  intro x y
  apply h.determines (u x y)
  refine ⟨fun a ↦ (u y x).1 a.symm,?_,?_⟩
  · intro i p q
    rw [(u y x).2.1 i q p,(k i).symm]
  · intro i j a p q
    rw [(u y x).2.2 j i a.symm q p,min_comm]

theorem Glued.band (u : Glued P e L O) (h : Cuts P n e) (k : ∀ i, Over (h.block i) (L i))
    {i j : Fin n} (p : x ∈ Band P e i) (q : y ∈ Band P e j) :
    O x y ∈ Band P e (min i j : Fin n) := by
  by_cases v : i = j
  · subst j
    rw [min_self,(u x y).2.1 i p q]
    refine ⟨(L i _ _).property,?_⟩
    intro a
    have b : L i ⟨x,p.1⟩ ⟨y,q.1⟩ = (h.block i).lo := Subtype.ext a
    rcases ((k i).zero _ _).mp b with s | s
    · exact p.2 (congrArg Subtype.val s)
    · exact q.2 (congrArg Subtype.val s)
  rw [(u x y).2.2 i j v p q]
  exact h.tip (min i j)

theorem Glued.zero (u : Glued P e L O) (h : Cuts P n e) (k : ∀ i, Over (h.block i) (L i))
    (x y : X) : O x y = P.lo ↔ x = P.lo ∨ y = P.lo := by
  refine ⟨?_,(u x y).1⟩
  intro z
  by_contra! a
  obtain ⟨i,p⟩ := h.locate a.1
  obtain ⟨j,q⟩ := h.locate a.2
  exact h.nonzero (i := min i j) (u.band h k (i := i) (j := j) p q) z

theorem Cuts.lastTip (h : Cuts P n e) : ∃ i : Fin n, P.hi ∈ Band P e i := by
  have hn := h.count
  let i : Fin n := ⟨n-1,by omega⟩
  have v : i.val+1 = n := by dsimp only [i]; omega
  have w := h.tip i
  rw [v,h.finish] at w
  exact ⟨i,w⟩

theorem Glued.one (u : Glued P e L O) (h : Cuts P n e) (k : ∀ i, Over (h.block i) (L i))
    (x y : X) : O x y = P.hi ↔ x = P.hi ∧ y = P.hi := by
  constructor
  · intro z
    have b := h.count
    have d := (h.strictChain (i := 0) (k := n) (by omega) le_rfl).2
    rw [h.start,h.finish] at d
    have w := not_or.mp (mt (u x y).1 (fun a ↦ d (a.symm.trans z)))
    obtain ⟨i,p⟩ := h.locate w.1
    obtain ⟨j,q⟩ := h.locate w.2
    have a := (u.band h k (i := i) (j := j) p q).1.2
    rw [z] at a
    have r : e ((min i j).val+1) = P.hi := P.top a
    have s : (min i j).val+1 = n := by
      have t := (min i j).isLt
      by_contra! l
      exact (h.strictChain (i := (min i j).val+1) (k := n) (by omega) le_rfl).2
        (r.trans h.finish.symm)
    have v : i = j := by
      have l : (min i j).val ≤ i.val := min_le_left i j
      have m : (min i j).val ≤ j.val := min_le_right i j
      omega
    subst j
    rw [min_self] at r
    rw [(u x y).2.1 i p q] at z
    have t : L i ⟨x,p.1⟩ ⟨y,q.1⟩ = (h.block i).hi := Subtype.ext (z.trans r.symm)
    have l := ((k i).one _ _).mp t
    exact ⟨(congrArg Subtype.val l.1).trans r,(congrArg Subtype.val l.2).trans r⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨i,p⟩ := h.lastTip
    rw [(u _ _).2.1 i p p]
    have a : (⟨P.hi,p.1⟩ : Pane P e i) = (h.block i).hi := Subtype.ext (P.top p.1.2).symm
    rw [a,(k i).topPair]
    exact P.top p.1.2

theorem Glued.mono (u : Glued P e L O) (h : Cuts P n e) (k : ∀ i, Over (h.block i) (L i)) :
    Increasing P.r O := by
  intro x y a b px py
  by_cases z : x = P.lo ∨ y = P.lo
  · rw [(u x y).1 z]
    exact P.lower _
  obtain ⟨v,w⟩ := not_or.mp z
  have v' : a ≠ P.lo := fun l ↦ v (P.bottom (l ▸ px))
  have w' : b ≠ P.lo := fun l ↦ w (P.bottom (l ▸ py))
  obtain ⟨i,p⟩ := h.locate v
  obtain ⟨j,q⟩ := h.locate w
  obtain ⟨s,p'⟩ := h.locate v'
  obtain ⟨t,q'⟩ := h.locate w'
  have g := h.sort (i := i) (k := s) p p' px
  have l := h.sort (i := j) (k := t) q q' py
  have m := u.band h k (i := i) (j := j) p q
  have r := u.band h k (i := s) (j := t) p' q'
  rcases (min_le_min g l).eq_or_lt with d | d
  · by_cases same : s = t
    · subst t
      rw [min_self] at d
      have ei := le_antisymm g (d ▸ min_le_left i j)
      have ej := le_antisymm l (d ▸ min_le_right i j)
      subst i
      subst j
      rw [(u x y).2.1 s p q,(u a b).2.1 s p' q']
      exact (k s).mono (x := ⟨x,p.1⟩) (y := ⟨y,q.1⟩) (u := ⟨a,p'.1⟩) (v := ⟨b,q'.1⟩) px py
    · rw [(u a b).2.2 s t same p' q',← d]
      exact m.1.2
  exact (h.cross d m.1 r).1

theorem Glued.lowerEdge (u : Glued P e L O) (h : Cuts P n e) (k : ∀ i, Over (h.block i) (L i))
    (i : Fin n) (p : y ∈ Pane P e i) : O (e i) y = e i := by
  rcases i with ⟨i,hi⟩
  change O (e i) y = e i
  cases i with
  | zero =>
    rw [h.start]
    exact (u _ _).1 (.inl rfl)
  | succ i =>
    let l : Fin n := ⟨i,by omega⟩
    let r : Fin n := ⟨i+1,hi⟩
    have v : l < r := by exact Nat.lt_succ_self i
    by_cases z : y = e (i+1)
    · subst y
      have b := h.tip l
      exact ((u _ _).2.1 l b b).trans (congrArg Subtype.val (k l).topPair)
    · have q : y ∈ Band P e r := ⟨p,z⟩
      rw [(u _ _).2.2 l r v.ne (h.tip l) q,min_eq_left v.le]

theorem Glued.restrictOp (u : Glued P e L O) (h : Cuts P n e) (k : ∀ i, Over (h.block i) (L i))
    (i : Fin n) (x y : Pane P e i) : O x y = (L i x y).val := by
  by_cases p : x.val = e i
  · have r : x = (h.block i).lo := Subtype.ext p
    rw [r,(k i).leftZero]
    exact u.lowerEdge h k i y.property
  by_cases q : y.val = e i
  · have r : y = (h.block i).lo := Subtype.ext q
    rw [r,(u.symm h k) _ _,(k i).symm,(k i).leftZero]
    exact u.lowerEdge h k i x.property
  exact (u _ _).2.1 i ⟨x.property,p⟩ ⟨y.property,q⟩

def claim_34 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X) (n : ℕ) (e : ℕ → X),
    Trellis P.r m j → ∀ (h : Cuts P n e) (L : LocalOps P e n), (∀ i, Over (h.block i) (L i)) →
    (∃! O, Glued P e L O) ∧
    (∀ O, Glued P e L O → Over P O ∧ ∀ (i : Fin n) (x y : Pane P e i), O x y = (L i x y).val)

theorem prove_claim_34 : claim_34 := by
  intro X P m j n e _ h L k
  exact ⟨h.operation L,fun _ u ↦
    ⟨⟨u.symm h k,u.zero h k,u.one h k,u.mono h k⟩,u.restrictOp h k⟩⟩

def CycleR (R : Reln X) (D : Set X) : Prop :=
  D.Nonempty ∧ ∀ a b : D, Mutual (subRel R D) a b

theorem pathsOnTwo (h : Ps R) (p : ∀ z, z = x ∨ z = y) (q : PathR R x w) : R x w := by
  induction q with
  | refl => exact h.refl _
  | @tail u v _ a b =>
    rcases p u with rfl | rfl
    · exact a
    rcases p v with rfl | rfl
    · exact h.refl _
    · exact b

def claim_35 : Prop :=
  ∀ (X : Type) (R : Reln X), Ps R →
    (∀ x, PathR R x x) ∧ TransR (PathR R) ∧ Equivalence (Mutual R) ∧
    (∀ D : Set X, CycleR R D → ∀ a b : D, a ≠ b → ∃ c : D, c ≠ a ∧ c ≠ b)

theorem prove_claim_35 : claim_35 := by
  intro X R h
  refine ⟨fun _ ↦ .refl,fun p q ↦ p.trans q,(components R).iseqv,?_⟩
  intro D k a b u
  have s : Ps (subRel R D) :=
    ⟨⟨a⟩,fun _ ↦ h.refl _,fun p q ↦ Subtype.ext (h.anti p q)⟩
  by_contra! l
  have p : ∀ x : D, x = a ∨ x = b := fun x ↦ or_iff_not_imp_left.mpr (l x)
  have q := k.2 a b
  exact u (s.anti (pathsOnTwo s p q.1) (pathsOnTwo s (fun x ↦ (p x).symm) q.2))

def CoordInc (R : Reln X) (F : Op X) : Prop :=
  (∀ x u y, R x u → R (F x y) (F u y)) ∧ (∀ x y v, R y v → R (F x y) (F x v))

def claim_36 : Prop :=
  ∀ (X : Type) (R : Reln X) (F : Op X), Ps R →
    (Increasing R F → CoordInc R F) ∧ (TransR R → CoordInc R F → Increasing R F)

theorem prove_claim_36 : claim_36 :=
  fun _ _ _ h ↦ ⟨fun k ↦ ⟨fun _ _ y p ↦ k p (h.refl y),fun x _ _ q ↦ k (h.refl x) q⟩,
    fun t k x y u v p q ↦ t (k.1 x u y p) (k.2 u y v q)⟩

def core5 (x : Five) : Prop := x = 1 ∨ x = 2 ∨ x = 3

def midSet : Set Five := {x | core5 x}

theorem coreInside (x : Five) : core5 x ↔ Inside five x := by
  change (x = 1 ∨ x = 2 ∨ x = 3) ↔ x ≠ 0 ∧ x ≠ 4
  fin_cases x <;> decide

def meetFive (x y : Five) : Five :=
  if x = y ∨ x = 0 ∨ y = 4 ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1) then x else y

def joinFive (x y : Five) : Five :=
  if x = y ∨ x = 0 ∨ y = 4 ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1) then y else x

theorem fiveTrellis : Trellis five.r meetFive joinFive := by
  refine ⟨five.ps,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;>
    simp only [flipR,five,fiveR] <;> decide +kernel

theorem fiveNotTrans : ¬ TransR five.r := by
  intro h
  have a : fiveR 1 2 := by unfold fiveR; decide
  have b : fiveR 2 3 := by unfold fiveR; decide
  have z : ¬ fiveR 1 3 := by unfold fiveR; decide
  exact z (h a b)

theorem fivePaths {x y : Five} (u : core5 x) (v : core5 y) :
    PathR (subRel five.r midSet) ⟨x,u⟩ ⟨y,v⟩ := by
  have k : ∀ a b : Five, core5 a → core5 b →
      fiveR a b ∨ ∃ c, core5 c ∧ fiveR a c ∧ fiveR c b := by
    unfold core5 fiveR
    decide +kernel
  rcases k x y u v with p | ⟨z,w,p,q⟩
  · exact .single p
  · exact .tail (b := (⟨z,w⟩ : midSet)) (.single p) q

def claim_37 : Prop :=
  Ps five.r ∧ CycleR five.r midSet ∧ Trellis five.r meetFive joinFive ∧ ¬TransR five.r ∧
    meetFive 1 2 = 1 ∧ joinFive 1 2 = 2 ∧ meetFive 2 3 = 2 ∧ joinFive 2 3 = 3 ∧
    meetFive 3 1 = 3 ∧ joinFive 3 1 = 1

theorem prove_claim_37 : claim_37 := by
  refine ⟨five.ps,⟨⟨1,Or.inl rfl⟩,?_⟩,fiveTrellis,fiveNotTrans,?_⟩
  · exact fun x y ↦ ⟨fivePaths x.property y.property,fivePaths y.property x.property⟩
  · decide +kernel

def fiveAddition (x y : Five) : Five :=
  if x = 0 ∨ y = 0 then 0 else if x = 4 ∨ y = 4 then 4 else
    ⟨1 + (x.val - 1 + (y.val - 1)) % 3,by omega⟩

def checkFive (x y : Five) : Bool := by
  exact decide (x = y ∨ x = 0 ∨ y = 4 ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1))

theorem fiveChecked (x y : Five) : fiveR x y ↔ checkFive x y = true :=
  by unfold fiveR checkFive; exact decide_eq_true_iff.symm

theorem incForm (R : Reln X) (A : Op X) : Increasing R A ↔
    ∀ x y u v, R x u → R y v → R (A x y) (A u v) := Iff.rfl

theorem rightForm (R : Reln X) (a : X) : RightTrans R a ↔
    ∀ x y, R a x → R x y → R a y := Iff.rfl

theorem leftForm (R : Reln X) (a : X) : LeftTrans R a ↔
    ∀ x y, R x y → R y a → R x a := Iff.rfl

theorem middleForm (R : Reln X) (a : X) : MiddleTrans R a ↔
    ∀ x y, R x a → R a y → R x y := Iff.rfl

def claim_38 : Prop :=
  CoordInc five.r fiveAddition ∧ five.r 1 2 ∧ fiveAddition 1 1 = 1 ∧
    fiveAddition 2 2 = 3 ∧ ¬five.r 1 3 ∧ ¬Increasing five.r fiveAddition

theorem prove_claim_38 : claim_38 := by
  simp only [claim_38,CoordInc,incForm,five,fiveChecked]
  decide +kernel

def claim_39 : Prop :=
  five.r 1 2 ∧ five.r 3 3 ∧ meetFive 1 3 = 3 ∧ meetFive 2 3 = 2 ∧
    ¬five.r 3 2 ∧ joinFive 1 3 = 1 ∧ joinFive 2 3 = 3 ∧ ¬five.r 1 3 ∧
    ¬Increasing five.r meetFive ∧ ¬Increasing five.r joinFive

theorem prove_claim_39 : claim_39 := by
  simp only [claim_39,incForm,five,fiveChecked]
  decide +kernel

def claim_40 : Prop :=
  ∀ x : Five, (RightTrans five.r x ↔ x = 0 ∨ x = 4) ∧
    (LeftTrans five.r x ↔ x = 0 ∨ x = 4) ∧ (MiddleTrans five.r x ↔ x = 0 ∨ x = 4) ∧
    (StablePoint five.r x ↔ x = 0 ∨ x = 4)

theorem prove_claim_40 : claim_40 := by
  have p : ∀ x : Five, (RightTrans five.r x ↔ x = 0 ∨ x = 4) ∧
      (LeftTrans five.r x ↔ x = 0 ∨ x = 4) ∧ (MiddleTrans five.r x ↔ x = 0 ∨ x = 4) := by
    simp only [rightForm,leftForm,middleForm,five,fiveChecked]
    decide +kernel
  intro x
  obtain ⟨r,l,m⟩ := p x
  exact ⟨r,l,m,fun h ↦ r.mp h.right,fun h ↦ ⟨r.mpr h,l.mpr h,m.mpr h⟩⟩

def Params (u v : Five) : Prop := core5 u ∧ core5 v ∧ fiveR u v

def overFive (u v x y : Five) : Five :=
  if x = 0 ∨ y = 0 then 0 else if x = 4 ∧ y = 4 then 4 else
    if x = 4 ∨ y = 4 then v else u

def groupFive (u v x y : Five) : Five :=
  if x = 0 ∧ y = 0 then 0 else if x = 4 ∨ y = 4 then 4 else
    if x = 0 ∨ y = 0 then u else v

def pickA : Fin 6 → Five := ![1,2,3,1,2,3]
def pickB : Fin 6 → Five := ![1,2,3,2,3,1]
def overList (i : Fin 6) : Op Five := overFive (pickA i) (pickB i)
def groupList (i : Fin 6) : Op Five := groupFive (pickA i) (pickB i)

theorem coreFlat {F : Op Five} (s : Com F) (k : Increasing five.r F) :
    ∀ x y, core5 x → core5 y → F x y = F 1 2 := by
  have ab : five.r 1 2 := by simp only [five,fiveChecked]; decide
  have bc : five.r 2 3 := by simp only [five,fiveChecked]; decide
  have ca : five.r 3 1 := by simp only [five,fiveChecked]; decide
  have eq31 : F 3 1 = F 1 2 := by
    apply five.anti (k ca ab)
    rw [s 3 1]
    exact k (five.refl _) bc
  have eq23 : F 2 3 = F 1 2 := by
    apply five.anti _ (k ab bc)
    rw [← eq31]
    exact k bc ca
  have eq11 : F 1 1 = F 1 2 := by
    apply five.anti (k (five.refl _) ab)
    rw [← eq31]
    exact k ca (five.refl _)
  have eq22 : F 2 2 = F 1 2 := by
    apply five.anti _ (k ab (five.refl _))
    rw [← eq23]
    exact k (five.refl _) bc
  have eq33 : F 3 3 = F 1 2 := by
    apply five.anti
    · rw [← eq31]
      exact k (five.refl _) ca
    · rw [← eq23]
      exact k bc (five.refl _)
  rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl)
  · exact eq11
  · rfl
  · exact (s _ _).trans eq31
  · exact s _ _
  · exact eq22
  · exact eq23
  · exact eq31
  · exact (s _ _).trans eq23
  · exact eq33

theorem fiveEdgeBound :
    ∀ u a b c : Five, core5 u → core5 a → core5 b → core5 c →
    fiveR a b → fiveR b c → fiveR c a →
    ((fiveR u a ∧ fiveR u b ∧ fiveR u c) ∨ (fiveR a u ∧ fiveR b u ∧ fiveR c u)) →
    a = b ∧ a = c := by
  simp only [core5,fiveChecked]
  decide +kernel

theorem edgeFlat {F : Op Five} (k : Increasing five.r F) {z : Five}
    (p : ∀ x, core5 x → core5 (F x z)) (u : core5 (F 1 2))
    (w : (∀ x, core5 x → five.r (F 1 2) (F x z)) ∨
      (∀ x, core5 x → five.r (F x z) (F 1 2))) :
    ∀ x, core5 x → F x z = F 1 z := by
  have a : core5 1 := .inl rfl
  have b : core5 2 := .inr (.inl rfl)
  have c : core5 3 := .inr (.inr rfl)
  have r : five.r 1 2 := by simp only [five,fiveChecked]; decide
  have s : five.r 2 3 := by simp only [five,fiveChecked]; decide
  have t : five.r 3 1 := by simp only [five,fiveChecked]; decide
  have v := fiveEdgeBound _ _ _ _ u (p _ a) (p _ b) (p _ c)
    (k r (five.refl z)) (k s (five.refl z)) (k t (five.refl z))
    (w.imp (fun l ↦ ⟨l _ a,l _ b,l _ c⟩) (fun l ↦ ⟨l _ a,l _ b,l _ c⟩))
  rintro x (rfl|rfl|rfl)
  · rfl
  · exact v.1.symm
  · exact v.2.symm

theorem repParam : ∀ u v, Params u v ↔ ∃ i : Fin 6, pickA i = u ∧ pickB i = v := by
  simp only [Params,core5,fiveChecked]
  decide +kernel

theorem repUnique : ∀ i j, pickA i = pickA j → pickB i = pickB j → i = j := by
  decide +kernel

theorem overRep {F : Op Five} (h : Over five F) :
    ∃ u v, Params u v ∧ F = overFive u v := by
  have a : core5 1 := .inl rfl
  have c : ∀ x y, core5 x → y ≠ 0 → core5 (F x y) := by
    intro x y hx hy
    obtain ⟨l,r⟩ := (coreInside x).mp hx
    exact (coreInside _).mpr ⟨h.nonzero l hy,fun p ↦ r (((h.one _ _).mp p).1)⟩
  have u := c 1 2 a (by decide)
  have w : ∀ x, core5 x → five.r (F 1 2) (F x 4) := by
    intro x hx
    rw [← coreFlat h.symm h.mono x x hx hx]
    exact h.mono (five.refl _) (five.upper _)
  have edge := edgeFlat (z := 4) h.mono (fun x hx ↦ c x 4 hx (by decide)) u (.inl w)
  refine ⟨F 1 2,F 1 4,⟨u,c 1 4 a (by decide),w 1 a⟩,?_⟩
  funext x y
  unfold overFive
  split
  · next p => exact (h.zero _ _).mpr p
  · next p =>
    obtain ⟨x0,y0⟩ := not_or.mp p
    split
    · next q => exact (h.one _ _).mpr q
    · next q =>
      split
      · next l =>
        rcases l with rfl | rfl
        · exact (h.symm _ _).trans (edge y ((coreInside _).mpr ⟨y0,fun v ↦ q ⟨rfl,v⟩⟩))
        · exact edge x ((coreInside _).mpr ⟨x0,fun v ↦ q ⟨v,rfl⟩⟩)
      · next l =>
        exact coreFlat h.symm h.mono _ _ ((coreInside _).mpr ⟨x0,(not_or.mp l).1⟩)
          ((coreInside _).mpr ⟨y0,(not_or.mp l).2⟩)

theorem groupRep {F : Op Five} (h : Grouping five F) :
    ∃ u v, Params u v ∧ F = groupFive u v := by
  have a : core5 1 := .inl rfl
  have c : ∀ x y, core5 x → y ≠ 4 → core5 (F x y) := by
    intro x y hx hy
    obtain ⟨l,r⟩ := (coreInside x).mp hx
    exact (coreInside _).mpr ⟨fun p ↦ l (((h.zero _ _).mp p).1),
      fun p ↦ ((h.one _ _).mp p).elim r hy⟩
  have v := c 1 2 a (by decide)
  have w : ∀ x, core5 x → five.r (F x 0) (F 1 2) := by
    intro x hx
    rw [← coreFlat h.symm h.mono x x hx hx]
    exact h.mono (five.refl _) (five.lower _)
  have edge := edgeFlat (z := 0) h.mono (fun x hx ↦ c x 0 hx (by decide)) v (.inr w)
  refine ⟨F 1 0,F 1 2,⟨c 1 0 a (by decide),v,w 1 a⟩,?_⟩
  funext x y
  unfold groupFive
  split
  · next p => exact (h.zero _ _).mpr p
  · next p =>
    split
    · next q => exact (h.one _ _).mpr q
    · next q =>
      obtain ⟨x1,y1⟩ := not_or.mp q
      split
      · next l =>
        rcases l with rfl | rfl
        · exact (h.symm _ _).trans (edge y ((coreInside _).mpr ⟨fun w ↦ p ⟨rfl,w⟩,y1⟩))
        · exact edge x ((coreInside _).mpr ⟨fun w ↦ p ⟨w,rfl⟩,x1⟩)
      · next l =>
        exact coreFlat h.symm h.mono _ _ ((coreInside _).mpr ⟨(not_or.mp l).1,x1⟩)
          ((coreInside _).mpr ⟨(not_or.mp l).2,y1⟩)

theorem overForm (P : Frame X) (O : Op X) :
    Over P O ↔ Com O ∧ (∀ x y, O x y = P.lo ↔ x = P.lo ∨ y = P.lo) ∧
      (∀ x y, O x y = P.hi ↔ x = P.hi ∧ y = P.hi) ∧ Increasing P.r O :=
  ⟨fun h ↦ ⟨h.symm,h.zero,h.one,h.mono⟩,fun h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

theorem groupForm (P : Frame X) (G : Op X) :
    Grouping P G ↔ Com G ∧ (∀ x y, G x y = P.lo ↔ x = P.lo ∧ y = P.lo) ∧
      (∀ x y, G x y = P.hi ↔ x = P.hi ∨ y = P.hi) ∧ Increasing P.r G :=
  ⟨fun h ↦ ⟨h.symm,h.zero,h.one,h.mono⟩,fun h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

theorem overSix : ∀ i, Over five (overList i) := by
  simp only [overForm,Com,incForm,five,fiveChecked]
  decide +kernel

theorem groupSix : ∀ i, Grouping five (groupList i) := by
  simp only [groupForm,Com,incForm,five,fiveChecked]
  decide +kernel

theorem overChoices {F : Op Five} : Over five F ↔ ∃ i, F = overList i := by
  constructor
  · intro h
    obtain ⟨u,v,p,rfl⟩ := overRep h
    obtain ⟨i,rfl,rfl⟩ := (repParam u v).mp p
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact overSix i

theorem groupChoices {F : Op Five} : Grouping five F ↔ ∃ i, F = groupList i := by
  constructor
  · intro h
    obtain ⟨u,v,p,rfl⟩ := groupRep h
    obtain ⟨i,rfl,rfl⟩ := (repParam u v).mp p
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact groupSix i

theorem overUnique : Function.Injective overList := by
  intro i j h
  exact repUnique i j (congrFun (congrFun h 1) 1) (congrFun (congrFun h 1) 4)

theorem groupUnique : Function.Injective groupList := by
  intro i j h
  exact repUnique i j (congrFun (congrFun h 1) 0) (congrFun (congrFun h 1) 1)

theorem cardByList {D : Type} {W : D → Prop} (L : Fin n → D) (k : ∀ i, W (L i))
    (u : Function.Injective L) (v : ∀ d, W d → ∃ i, d = L i) : Nat.card {d // W d} = n := by
  let f : Fin n → {d // W d} := fun i ↦ ⟨L i,k i⟩
  have b : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ u (congrArg Subtype.val h),?_⟩
    rintro ⟨a,p⟩
    obtain ⟨i,rfl⟩ := v a p
    exact ⟨i,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f b),Nat.card_fin]

def claim_41 : Prop :=
  (∀ F, Over five F ↔ ∃ u v, Params u v ∧ F = overFive u v) ∧
  (∀ F, Grouping five F ↔ ∃ u v, Params u v ∧ F = groupFive u v) ∧
  Nat.card {F // Over five F} = 6 ∧ Nat.card {F // Grouping five F} = 6

theorem prove_claim_41 : claim_41 := by
  refine ⟨fun _ ↦ ⟨overRep,?_⟩,fun _ ↦ ⟨groupRep,?_⟩,
    cardByList overList overSix overUnique (fun _ ↦ overChoices.mp),
    cardByList groupList groupSix groupUnique (fun _ ↦ groupChoices.mp)⟩
  · rintro ⟨u,v,p,rfl⟩
    obtain ⟨i,rfl,rfl⟩ := (repParam u v).mp p
    exact overSix i
  · rintro ⟨u,v,p,rfl⟩
    obtain ⟨i,rfl,rfl⟩ := (repParam u v).mp p
    exact groupSix i

def claim_42 : Prop :=
  ∀ (X : Type) (P : Frame X),
    (∀ T, NormOp P T → PositiveT P T → Over P T) ∧
    (∀ O, Over P O → (NormOp P O ∧ PositiveT P O ↔ Assoc O ∧ IdentityAt O P.hi)) ∧
    (∀ S, CoNormOp P S → PositiveS P S → Grouping P S) ∧
    (∀ G, Grouping P G → (CoNormOp P G ∧ PositiveS P G ↔ Assoc G ∧ IdentityAt G P.lo))

theorem prove_claim_42 : claim_42 := by
  intro X P
  refine ⟨fun _ h k ↦ h.over k,fun _ h ↦ ?_,
    fun _ h k ↦ groupFromDual (h.over k),fun _ h ↦ ?_⟩
  · exact ⟨fun k ↦ ⟨k.1.assoc,k.1.ident⟩,
      fun k ↦ ⟨⟨h.mono,h.symm,k.1,k.2⟩,h.zero⟩⟩
  · exact ⟨fun k ↦ ⟨k.1.assoc,k.1.ident⟩,
      fun k ↦ ⟨⟨h.dual.mono,h.symm,k.1,k.2⟩,h.one⟩⟩

def claim_43 : Prop :=
  Over five (overFive 1 1) ∧ Assoc (overFive 1 1) ∧ overFive 1 1 2 4 = 1 ∧
    ¬ IdentityAt (overFive 1 1) 4 ∧ Grouping five (groupFive 1 1) ∧
    Assoc (groupFive 1 1) ∧ ¬ IdentityAt (groupFive 1 1) 0

theorem prove_claim_43 : claim_43 := by
  refine ⟨overSix 0,?_,rfl,?_,groupSix 0,?_,?_⟩ <;>
    simp only [Assoc,IdentityAt] <;> decide +kernel

def negTab (a b c : Five) : Five → Five := ![4,a,b,c,0]

def negFive : Fin 3 → Five → Five :=
  ![negTab 1 3 2,negTab 3 2 1,negTab 2 1 3]

theorem negForm (P : Frame X) (N : X → X) :
    Negation P N ↔ (∀ x y, P.r x y → P.r (N y) (N x)) ∧ N P.lo = P.hi ∧
      N P.hi = P.lo ∧ ∀ x, N (N x) = x :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h.rev,h.zero,h.one,h.inv⟩,
    fun h ↦ ⟨fun a ↦ h.1 _ _ a,h.2.1,h.2.2.1,h.2.2.2⟩⟩

theorem negThree : ∀ i, Negation five (negFive i) := by
  simp only [negForm,five,fiveChecked]
  decide +kernel

theorem negExhaust :
    ∀ a b c : Five, Negation five (negTab a b c) →
      ∃ i, ∀ x, negTab a b c x = negFive i x := by
  simp only [negForm,five,fiveChecked]
  decide +kernel

theorem negComplete (N : Five → Five) (h : Negation five N) : ∃ i, N = negFive i := by
  have w : N = negTab (N 1) (N 2) (N 3) := by
    funext x
    fin_cases x
    · exact h.zero
    · rfl
    · rfl
    · rfl
    · exact h.one
  rw [w] at h ⊢
  obtain ⟨i,p⟩ := negExhaust _ _ _ h
  exact ⟨i,funext p⟩

def claim_44 : Prop :=
  (∀ N, Negation five N ↔ ∃ i, N = negFive i) ∧ Nat.card {N // Negation five N} = 3

theorem prove_claim_44 : claim_44 := by
  have u : ∀ i j, negFive i 1 = negFive j 1 → i = j := by decide +kernel
  refine ⟨fun N ↦ ⟨negComplete N,?_⟩,cardByList negFive negThree
    (fun i j p ↦ u i j (congrFun p 1)) negComplete⟩
  rintro ⟨i,rfl⟩
  exact negThree i

def levelFive : Five → Fin 3 := ![0,1,1,1,2]
def repFive : Fin 3 → Five := ![0,1,4]
def keyFive (i : Fin 3) : Classes five.r := cls five.r (repFive i)

theorem midCommon {a b : Five} (p : core5 a) (q : core5 b) : cls five.r a = cls five.r b := by
  have t : ∀ {x y : Five}, core5 x → core5 y → PathR five.r x y :=
    fun u v ↦ Relation.ReflTransGen.lift (fun z : midSet ↦ z.val)
      (fun _ _ l ↦ l) _ _ (fivePaths u v)
  exact cls_eq.mpr ⟨t p q,t q p⟩

theorem reduceFive (x : Five) : cls five.r x = keyFive (levelFive x) := by
  fin_cases x
  · rfl
  · rfl
  · exact midCommon (a := 2) (b := 1) (.inr (.inl rfl)) (.inl rfl)
  · exact midCommon (a := 3) (b := 1) (.inr (.inr rfl)) (.inl rfl)
  · rfl

theorem levelPath {a b : Five} (h : PathR five.r a b) : levelFive a ≤ levelFive b := by
  have p : ∀ x y, five.r x y → levelFive x ≤ levelFive y := by
    simp only [five,fiveChecked]
    decide +kernel
  induction h with
  | refl => exact le_rfl
  | tail _ q ih => exact ih.trans (p _ _ q)

theorem chainThree (i j : Fin 3) : classRel five.r (keyFive i) (keyFive j) ↔ i ≤ j := by
  have p : ∀ a b, a ≤ b → five.r (repFive a) (repFive b) := by
    simp only [five,fiveChecked]
    decide +kernel
  have q : ∀ a, levelFive (repFive a) = a := by decide +kernel
  constructor
  · intro z
    have v := levelPath (a := repFive i) (b := repFive j) z
    rwa [q,q] at v
  · exact fun z ↦ Relation.ReflTransGen.single (p _ _ z)

theorem keyFiveBij : Function.Bijective keyFive := by
  constructor
  · intro i j p
    have h := (classFrame five).refl (keyFive i)
    exact le_antisymm ((chainThree i j).mp (by rw [← p]; exact h))
      ((chainThree j i).mp (by rw [← p]; exact h))
  · intro v
    induction v using Quotient.inductionOn with
    | _ a => exact ⟨levelFive a,(reduceFive a).symm⟩

def quoteTable : Op (Fin 3) :=
  ![![0,0,0],![0,1,1],![0,1,2]]

def claim_45 : Prop :=
    Function.Bijective keyFive ∧ Nat.card (Classes five.r) = 3 ∧
    (∀ x, cls five.r x = keyFive (levelFive x)) ∧
    (∀ i j, classRel five.r (keyFive i) (keyFive j) ↔ i ≤ j) ∧
    (∀ (O : Op Five) (h : Over five O) (i j : Fin 3),
      classOp five.ps h.mono (keyFive i) (keyFive j) = keyFive (quoteTable i j))

theorem prove_claim_45 : claim_45 := by
  refine ⟨keyFiveBij,?_,reduceFive,chainThree,?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective keyFive keyFiveBij),Nat.card_fin]
  intro O h i j
  obtain ⟨t,rfl⟩ := overChoices.mp h
  have p : ∀ k a b, levelFive (overList k (repFive a) (repFive b)) = quoteTable a b := by
    decide +kernel
  change cls five.r (overList t (repFive i) (repFive j)) = _
  rw [reduceFive,p]

def joinRows (m F G : Op Five) : Op Five := fun x y ↦ m (F x y) (G x y)

def claim_46 : Prop :=
  ∃ F G, Over five F ∧ Over five G ∧ F = overFive 1 1 ∧ G = overFive 2 3 ∧
    ¬ Over five (joinRows meetFive F G) ∧ ¬ Over five (joinRows joinFive F G) ∧
    joinRows meetFive F G 1 1 = 1 ∧ joinRows meetFive F G 1 4 = 3 ∧ ¬ five.r 1 3 ∧
    joinRows joinFive F G 1 1 = 2 ∧ joinRows joinFive F G 1 4 = 1 ∧ ¬ five.r 2 1

theorem prove_claim_46 : claim_46 := by
  refine ⟨overFive 1 1,overFive 2 3,overSix 0,overSix 4,rfl,rfl,?_,?_,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro h
    have u : ¬ five.r 1 3 := by simp only [five,fiveChecked]; decide
    exact u (h.mono (five.refl 1) (five.upper 1))
  · intro h
    have u : ¬ five.r 2 1 := by simp only [five,fiveChecked]; decide
    exact u (h.mono (five.refl 1) (five.upper 1))
  all_goals simp only [five,fiveChecked]; decide

def rotTab (a b c : Five) : Five → Five := ![0,a,b,c,4]
def rotFive : Fin 3 → Five → Five :=
  ![rotTab 1 2 3,rotTab 2 3 1,rotTab 3 1 2]
def rotBack : Fin 3 → Fin 3 := ![0,2,1]

theorem rotLaws : ∀ i, (∀ x, rotFive (rotBack i) (rotFive i x) = x) ∧
    (∀ x, rotFive i (rotFive (rotBack i) x) = x) ∧
    (∀ x y, five.r x y ↔ five.r (rotFive i x) (rotFive i y)) := by
  simp only [five,fiveChecked]
  decide +kernel

def rotPerm (i : Fin 3) : Five ≃ Five :=
  ⟨rotFive i,rotFive (rotBack i),(rotLaws i).1,(rotLaws i).2.1⟩

theorem rotAuto (i : Fin 3) : Automorph five (rotPerm i) := (rotLaws i).2.2

theorem rotExhaust :
    ∀ a b c : Five, (∀ x y, five.r x y ↔ five.r (rotTab a b c x) (rotTab a b c y)) →
      ∃ i, ∀ x, rotTab a b c x = rotFive i x := by
  simp only [five,fiveChecked]
  decide +kernel

theorem rotComplete (r : Five ≃ Five) (h : Automorph five r) : ∃ i, r = rotPerm i := by
  have z : ∀ x, r x = rotTab (r 1) (r 2) (r 3) x := by
    intro x
    fin_cases x
    · exact h.left
    · rfl
    · rfl
    · rfl
    · exact h.right
  have q : ∀ x y, five.r x y ↔
      five.r (rotTab (r 1) (r 2) (r 3) x) (rotTab (r 1) (r 2) (r 3) y) := by
    intro x y
    rw [← z x,← z y]
    exact h x y
  obtain ⟨i,p⟩ := rotExhaust _ _ _ q
  exact ⟨i,Equiv.ext fun x ↦ (z x).trans (p x)⟩

def orbitId (i : Fin 6) : ℕ := i.val / 3

def rotIndex : Fin 3 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5],![2,0,1,5,3,4],![1,2,0,4,5,3]]

theorem rotAction :
    ∀ i j, conjugateOp (rotPerm i) (overList j) = overList (rotIndex i j) ∧
      conjugateOp (rotPerm i) (groupList j) = groupList (rotIndex i j) := by
  have e : ∀ i j x y, conjugateOp (rotPerm i) (overList j) x y = overList (rotIndex i j) x y ∧
      conjugateOp (rotPerm i) (groupList j) x y = groupList (rotIndex i j) x y := by
    decide +kernel
  exact fun i j ↦ ⟨funext fun x ↦ funext fun y ↦ (e i j x y).1,
    funext fun x ↦ funext fun y ↦ (e i j x y).2⟩

def SameOrbit (A B : Op Five) : Prop := ∃ r, Automorph five r ∧ conjugateOp r A = B

theorem orbitCriterion {D : Fin 6 → Op Five} (u : Function.Injective D)
    (p : ∀ i j, conjugateOp (rotPerm i) (D j) = D (rotIndex i j)) (i j : Fin 6) :
    SameOrbit (D i) (D j) ↔ orbitId i = orbitId j := by
  have t : ∀ x y, (∃ k, rotIndex k x = y) ↔ orbitId x = orbitId y := by decide +kernel
  rw [← t]
  constructor
  · rintro ⟨r,h,l⟩
    obtain ⟨k,rfl⟩ := rotComplete _ h
    exact ⟨k,u ((p k i).symm.trans l)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,rotAuto k,p k i⟩

def claim_47 : Prop :=
  (∀ r, Automorph five r ↔ ∃ i, r = rotPerm i) ∧
  Nat.card {r // Automorph five r} = 3 ∧
  (∀ F, Over five F ↔ ∃ i, F = overList i) ∧
  (∀ G, Grouping five G ↔ ∃ i, G = groupList i) ∧
  (∀ i j, conjugateOp (rotPerm i) (overList j) = overList (rotIndex i j) ∧
    conjugateOp (rotPerm i) (groupList j) = groupList (rotIndex i j)) ∧
  (∀ i j, SameOrbit (overList i) (overList j) ↔ orbitId i = orbitId j) ∧
  (∀ i j, SameOrbit (groupList i) (groupList j) ↔ orbitId i = orbitId j)

theorem prove_claim_47 : claim_47 := by
  have k : ∀ i j, rotFive i 1 = rotFive j 1 → i = j := by decide +kernel
  have u : Function.Injective rotPerm := fun i j p ↦ k i j (Equiv.congr_fun p 1)
  refine ⟨fun r ↦ ⟨rotComplete r,?_⟩,cardByList rotPerm rotAuto u rotComplete,
    fun _ ↦ overChoices,fun _ ↦ groupChoices,rotAction,
    orbitCriterion overUnique (fun i j ↦ (rotAction i j).1),
    orbitCriterion groupUnique (fun i j ↦ (rotAction i j).2)⟩
  rintro ⟨i,rfl⟩
  exact rotAuto i

def claim_48 : Prop :=
  Com meetFive ∧ IdentityAt meetFive 4 ∧ ¬ Assoc meetFive ∧ Factors meetFive meetFive id ∧
  meetFive (meetFive 2 1) 3 = 3 ∧ meetFive 1 (meetFive 2 3) = 1 ∧
    ¬ Migrates meetFive meetFive meetFive

theorem prove_claim_48 : claim_48 := by
  refine ⟨fiveTrellis.meet.com five.ps,?_,?_,fun _ _ ↦ rfl,rfl,rfl,?_⟩
  · unfold IdentityAt
    decide +kernel
  · exact fun a ↦ fiveNotTrans ((fiveTrellis.meet.transAssoc five.ps).mpr a)
  · intro m
    have u : (3 : Five) ≠ 1 := by decide
    exact u (m 2 1 3)

def claim_49 : Prop :=
  ∀ F, Over five F → (∀ x, core5 x → F x x = F 1 2) ∧ ¬ IdemOp F

theorem prove_claim_49 : claim_49 := by
  intro F h
  have v := coreFlat h.symm h.mono
  refine ⟨fun _ p ↦ v _ _ p p,?_⟩
  intro k
  have g := (v 1 1 (.inl rfl) (.inl rfl)).trans
    (v 2 2 (.inr (.inl rfl)) (.inr (.inl rfl))).symm
  rw [k,k] at g
  exact (by decide : (1 : Five) ≠ 2) g

def claim_50 : Prop :=
  ∀ F, Over five F → (∃ u v, Params u v ∧ F = overFive u v ∧ F u u = u) ∧
    ¬ ArchOp five F ∧ ¬ LimitOp five F

theorem prove_claim_50 : claim_50 := by
  intro F h
  obtain ⟨u,v,p,rfl⟩ := overRep h
  have k := (coreInside u).mp p.1
  have a : overFive u v u u = u := by
    have l : u ≠ 0 := k.1
    have r : u ≠ 4 := k.2
    simp [overFive,l,r]
  have b : ¬ ArchOp five (overFive u v) := by
    intro w
    exact (((prove_claim_25 _ _ _ h w u).mp a).elim k.1 k.2)
  exact ⟨⟨u,v,p,rfl,a⟩,b,fun t ↦ b (prove_claim_23 _ _ _ h t)⟩

abbrev Pt := ↥unitInterval
abbrev Sq := Pt × Pt

def normalFrame (X : Type) [PartialOrder X] [BoundedOrder X] : Frame X :=
  ⟨(· ≤ ·),⊥,⊤,le_refl,fun p q ↦ le_antisymm p q,fun _ ↦ bot_le,fun _ ↦ le_top⟩

abbrev unitF := normalFrame Pt
abbrev squareF := normalFrame Sq

theorem prodNorm : NormOp unitF (· * ·) := by
  refine ⟨?_,mul_comm,mul_assoc,fun x ↦ ⟨one_mul x,mul_one x⟩⟩
  intro a b c d p q
  exact mul_le_mul (show a ≤ c from p) (show b ≤ d from q) bot_le bot_le

theorem prodOver : Over unitF (· * ·) := prodNorm.over (fun _ _ ↦ mul_eq_zero)

noncomputable def average (u : Sq) : Pt :=
  ⟨(u.1.val + u.2.val)/2,by
    constructor
    · linarith [u.1.property.1,u.2.property.1]
    · linarith [u.1.property.2,u.2.property.2]⟩

def diagon (x : Pt) : Sq := (x,x)

theorem avgStrict : StrictMono average := by
  intro u v h
  change (u.1.val + u.2.val)/2 < (v.1.val + v.2.val)/2
  rcases Prod.lt_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
  · exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le a b) (by norm_num)
  · exact div_lt_div_of_pos_right (add_lt_add_of_le_of_lt a b) (by norm_num)

theorem avgFaith : Faithful squareF unitF average := by
  have l : average squareF.lo = unitF.lo := by
    apply Subtype.ext
    change ((0:ℝ) + 0)/2 = 0
    norm_num
  have r : average squareF.hi = unitF.hi := by
    apply Subtype.ext
    change ((1:ℝ) + 1)/2 = 1
    norm_num
  refine ⟨fun a ↦ avgStrict.monotone a,?_,?_⟩
  · intro x
    refine ⟨?_,fun e ↦ e ▸ l⟩
    intro p
    by_contra h
    have z := avgStrict (lt_of_le_of_ne (show squareF.lo ≤ x from bot_le) (Ne.symm h))
    rw [p,l] at z
    exact lt_irrefl _ z
  · intro x
    refine ⟨?_,fun e ↦ e ▸ r⟩
    intro p
    by_contra h
    have z := avgStrict (lt_of_le_of_ne (show x ≤ squareF.hi from le_top) h)
    rw [p,r] at z
    exact lt_irrefl _ z

theorem diagFaith : Faithful unitF squareF diagon :=
  ⟨fun p ↦ ⟨p,p⟩,fun _ ↦ ⟨congrArg Prod.fst,fun p ↦ congrArg diagon p⟩,
    fun _ ↦ ⟨congrArg Prod.fst,fun p ↦ congrArg diagon p⟩⟩

noncomputable def squareOp : Op Sq := transfer average diagon (· * ·)
noncomputable def quarter : Pt := ⟨1/4,by constructor <;> norm_num⟩
noncomputable def threeQuarters : Pt := ⟨3/4,by constructor <;> norm_num⟩
noncomputable def midPt : Pt := ⟨1/2,by constructor <;> norm_num⟩
noncomputable def pairE : Sq := (quarter,threeQuarters)
noncomputable def pairF : Sq := (threeQuarters,quarter)

theorem midBounds : (0 : Pt) < midPt ∧ midPt < 1 := by
  change (0 : ℝ) < 1/2 ∧ (1:ℝ)/2 < 1
  norm_num

theorem squareStrict : StrictOp squareF squareOp := by
  intro x y z a b
  have p : (0 : Pt) < average x :=
    lt_of_le_of_ne bot_le (Ne.symm (fun e ↦ a ((avgFaith.zero x).mp e)))
  have q := avgStrict (lt_of_le_of_ne (show y ≤ z from b.1) b.2)
  have u : average x * average y < average x * average z :=
    mul_lt_mul_of_pos_left q p
  exact ⟨⟨u.le,u.le⟩,fun e ↦ u.ne (congrArg Prod.fst e)⟩

def Parallel (R : Reln X) (x y : X) := ¬R x y ∧ ¬R y x

def claim_51 : Prop :=
  Faithful squareF unitF average ∧ Over squareF squareOp ∧ StrictOp squareF squareOp ∧
    Parallel squareF.r pairE pairF ∧ squareOp squareF.hi pairE = squareOp squareF.hi pairF ∧
    ¬ CancelLaw squareF squareOp

theorem prove_claim_51 : claim_51 := by
  have q : quarter < threeQuarters := by
    change (1:ℝ)/4 < 3/4
    norm_num
  have u : Parallel squareF.r pairE pairF :=
    ⟨fun p ↦ q.not_ge p.2,fun p ↦ q.not_ge p.1⟩
  have w : average pairE = average pairF := by
    apply Subtype.ext
    change ((1:ℝ)/4 + 3/4)/2 = (3/4 + 1/4)/2
    rw [add_comm]
  have z : squareOp squareF.hi pairE = squareOp squareF.hi pairF := by
    unfold squareOp transfer
    rw [w]
  refine ⟨avgFaith,transferOver avgFaith diagFaith prodOver,squareStrict,u,z,?_⟩
  intro h
  rcases h _ _ _ z with a|a
  · exact top_ne_bot (α := Sq) a
  · exact u.1 (a ▸ squareF.refl _)

theorem powersLift {r : X → Pt} {f : Pt → X} (p : ∀ t, r (f t) = t)
    (P : Frame X) (x : X) {n : ℕ} (v : 2 ≤ n) :
    opPow P (transfer r f (· * ·)) x n = f (r x ^ n) := by
  induction n,v using Nat.le_induction with
  | base =>
    change f (r x * r x) = f (r x ^ 2)
    rw [sq]
  | succ n hn ih =>
    rw [opPow_step _ _ _ (by omega),ih,pow_succ]
    unfold transfer
    rw [p]

theorem realPowers (q : Pt) (n : ℕ) : (q ^ n : Pt).val = q.val ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,pow_succ,← ih]; rfl

theorem smallPowers {q t : Pt} (h : q < 1) (k : 0 < t) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n → q ^ n < t := by
  have l : q.val < 1 := h
  have u : 0 < t.val := k
  obtain ⟨j,v⟩ := exists_pow_lt_of_lt_one u l
  refine ⟨max 2 j,le_max_left _ _,?_⟩
  intro n hn
  change (q ^ n : Pt).val < t.val
  rw [realPowers]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one q.property.1 q.property.2
    ((le_max_right 2 j).trans hn)) v

theorem Faithful.interiorPt {r : X → Pt} (h : Faithful P unitF r) (a : Inside P x) :
    0 < r x ∧ r x < 1 :=
  ⟨lt_of_le_of_ne bot_le (Ne.symm fun q ↦ a.1 ((h.zero _).mp q)),
    lt_of_le_of_ne le_top (fun q ↦ a.2 ((h.one _).mp q))⟩

def Hole (x : Pt) : Prop := ∃ m : ℕ, 1 ≤ m ∧ x = midPt ^ (2 ^ m : ℕ)

def RareSet (x : Pt) : Prop := 0 < x ∧ x ≤ midPt ∧ ¬ Hole x

abbrev Extra := Option Pt

def extraR : Reln Extra
  | some u, some v => u ≤ v
  | some u, none => u = 0 ∨ RareSet u
  | none, some v => v = 1
  | none, none => True

theorem rareHalf {u : Pt} (h : u = 0 ∨ RareSet u) : u ≤ midPt :=
  h.elim (fun p ↦ p ▸ midBounds.1.le) (fun p ↦ p.2.1)

def extraF : Frame Extra where
  r := extraR
  lo := some 0
  hi := some 1
  refl := by rintro (_|x); exact True.intro; exact le_rfl
  anti := by
    rintro (_|x) (_|y) p q
    · rfl
    · exact (midBounds.2.not_ge ((show y = (1 : Pt) from p).symm.trans_le (rareHalf q))).elim
    · exact (midBounds.2.not_ge ((show x = (1 : Pt) from q).symm.trans_le (rareHalf p))).elim
    · exact congrArg some (le_antisymm p q)
  lower := by rintro (_|x); exact .inl rfl; exact bot_le
  upper := by rintro (_|x); exact rfl; exact le_top

noncomputable def extraProj : Extra → Pt
  | some x => x
  | none => midPt

theorem extraProject : Faithful extraF unitF extraProj := by
  constructor
  · rintro (_|x) (_|y) p
    · exact le_rfl
    · exact midBounds.2.le.trans_eq (show y = (1 : Pt) from p).symm
    · exact rareHalf p
    · exact p
  · rintro (_|x)
    · exact ⟨fun p ↦ (midBounds.1.ne' p).elim,fun p ↦ nomatch p⟩
    · exact ⟨congrArg some,Option.some.inj⟩
  · rintro (_|x)
    · exact ⟨fun p ↦ (midBounds.2.ne p).elim,fun p ↦ nomatch p⟩
    · exact ⟨congrArg some,Option.some.inj⟩

theorem extraEmbed : Faithful unitF extraF some :=
  ⟨fun p ↦ p,fun _ ↦ ⟨Option.some.inj,congrArg some⟩,fun _ ↦ ⟨Option.some.inj,congrArg some⟩⟩

noncomputable def extraOp : Op Extra := transfer extraProj some (· * ·)

theorem extraPower (x : Extra) {n : ℕ} (p : 2 ≤ n) :
    opPow extraF extraOp x n = some (extraProj x ^ n) :=
  powersLift (r := extraProj) (f := some) (fun _ ↦ rfl) _ _ p

theorem halfAnti : StrictAnti (fun i : ℕ ↦ midPt ^ i) :=
  pow_right_strictAnti₀ midBounds.1 midBounds.2

theorem skipHoles {q : Pt} (u : 0 < q) (v : q < 1) {n : ℕ} (z : 2 ≤ n)
    (p : q^n ≤ midPt) : RareSet (q^n) ∨ RareSet (q^(n+1)) := by
  have t := pow_right_strictAnti₀ u v
  have w : q^(n+1) < q^n := t (Nat.lt_succ_self n)
  by_cases a : Hole (q^n)
  · refine .inr ⟨pow_pos u _,w.le.trans p,?_⟩
    obtain ⟨i,_,hi⟩ := a
    rintro ⟨j,_,hj⟩
    have l : i < j := by
      by_contra! k
      have b := halfAnti.antitone (Nat.pow_le_pow_right (by decide : 0 < 2) k)
      rw [hi,hj] at w
      exact w.not_ge b
    have e : 2 ^ i + 2 ^ i ≤ (2 : ℕ)^j := by
      rw [← mul_two,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) l
    have r : q ^ (n + n) < q ^ (n + 1) := t (by omega)
    rw [pow_add,hi,← pow_add,hj] at r
    exact r.not_ge (halfAnti.antitone e)
  exact .inl ⟨pow_pos u _,p,a⟩

theorem rareBelow (x : Pt) (p : RareSet x) : StrictR extraF.r (some x) none :=
  ⟨.inr p,fun z ↦ nomatch z⟩

theorem extraArch : ArchOp extraF extraOp := by
  intro x y hx hy
  obtain ⟨u,v⟩ := extraProject.interiorPt hx
  cases y with
  | some y =>
    obtain ⟨n,hn,w⟩ := smallPowers v (extraProject.interiorPt hy).1
    have b : extraProj x ^ n < y := w n le_rfl
    refine ⟨n,by omega,?_⟩
    rw [extraPower x hn]
    exact ⟨b.le,fun z ↦ b.ne (Option.some.inj z)⟩
  | none =>
    obtain ⟨n,hn,p⟩ := smallPowers v midBounds.1
    rcases skipHoles u v hn (p n le_rfl).le with w | w
    · refine ⟨n,by omega,?_⟩
      rw [extraPower x hn]
      exact rareBelow _ w
    · refine ⟨n+1,by omega,?_⟩
      rw [extraPower x (by omega)]
      exact rareBelow _ w

theorem missingPower {m : ℕ} (p : 1 ≤ m) :
    Parallel extraF.r (some (midPt ^ ((2:ℕ)^m))) none := by
  have u : 0 < midPt ^ ((2:ℕ)^m) := pow_pos midBounds.1 _
  have v : midPt ^ ((2:ℕ)^m) < 1 :=
    pow_lt_one₀ midBounds.1.le midBounds.2 (by positivity)
  exact ⟨fun w ↦ Or.elim w u.ne' (fun a ↦ a.2.2 ⟨m,p,rfl⟩),v.ne⟩

theorem extraNotLimit : ¬ LimitOp extraF extraOp := by
  intro h
  have u : Inside extraF none := ⟨(fun a ↦ nomatch a),(fun a ↦ nomatch a)⟩
  obtain ⟨N,z,b⟩ := h _ _ u u.1
  have g : N ≤ (2 : ℕ)^N := Nat.lt_two_pow_self.le
  have p := (b _ g).1
  rw [extraPower _ (z.trans g)] at p
  exact (missingPower (m := N) (by omega)).1 p

theorem thirdRare : RareSet (midPt ^ (3 : ℕ)) := by
  refine ⟨pow_pos midBounds.1 _,?_,?_⟩
  · have w : midPt ^ (3:ℕ) < midPt ^ (1:ℕ) := halfAnti (by decide)
    simpa using w.le
  rintro ⟨m,hm,p⟩
  have e : 3 = (2:ℕ)^m := halfAnti.injective p
  rcases hm.eq_or_lt with rfl | k
  · norm_num at e
  · have g : (2:ℕ)^2 ≤ 2^m := Nat.pow_le_pow_right (by decide) k
    omega

def claim_52 : Prop :=
  Ps extraF.r ∧ Faithful extraF unitF extraProj ∧
    StrictR extraF.r (some (midPt ^ (4:ℕ))) (some (midPt ^ (3:ℕ))) ∧
    StrictR extraF.r (some (midPt ^ (3:ℕ))) none ∧
    Parallel extraF.r (some (midPt ^ (4:ℕ))) none ∧
    ¬ TransR extraF.r ∧ ¬ ChainR extraF.r ∧ Over extraF extraOp ∧
    (∀ x, Inside extraF x → ∀ n, 2 ≤ n → opPow extraF extraOp x n = some (extraProj x ^ n)) ∧
    ArchOp extraF extraOp ∧ ¬ LimitOp extraF extraOp

theorem prove_claim_52 : claim_52 := by
  have p : midPt ^ (4:ℕ) < midPt ^ (3:ℕ) := halfAnti (by decide)
  have q := rareBelow _ thirdRare
  have w : Parallel extraF.r (some (midPt ^ (4:ℕ))) none := missingPower (m := 2) (by decide)
  have a : StrictR extraF.r (some (midPt ^ (4:ℕ))) (some (midPt ^ (3:ℕ))) :=
    ⟨p.le,fun z ↦ p.ne (Option.some.inj z)⟩
  exact ⟨extraF.ps,extraProject,a,q,w,fun t ↦ w.1 (t a.1 q.1),
    fun t ↦ (t _ _).elim w.1 w.2,transferOver extraProject extraEmbed prodOver,
    fun x _ _ hn ↦ extraPower x hn,extraArch,extraNotLimit⟩

theorem minimumOver : Over unitF min := by
  refine ⟨min_comm,?_,?_,fun p q ↦ min_le_min p q⟩
  · intro x y
    change min x y = ⊥ ↔ x = ⊥ ∨ y = ⊥
    rw [← le_bot_iff,min_le_iff,le_bot_iff,le_bot_iff]
  · intro x y
    change min x y = ⊤ ↔ x = ⊤ ∧ y = ⊤
    rw [← top_le_iff,le_min_iff,top_le_iff,top_le_iff]

def claim_53 : Prop := Over unitF min ∧ ¬ ArchOp unitF min

theorem prove_claim_53 : claim_53 := by
  refine ⟨minimumOver,?_⟩
  intro k
  exact ((prove_claim_25 _ _ _ minimumOver k midPt).mp (min_self _)).elim
    midBounds.1.ne' midBounds.2.ne

abbrev RingExt := Pt ⊕ Fin 3

def tri (i j : Fin 3) : Prop := i = j ∨ i + 1 = j

def ringR : Reln RingExt
  | .inl x, .inl y => x ≤ y
  | .inl x, .inr _ => x ≤ midPt
  | .inr _, .inl y => midPt < y
  | .inr a, .inr b => tri a b

def ringF : Frame RingExt where
  r := ringR
  lo := .inl 0
  hi := .inl 1
  refl := by rintro (x|a); exact le_rfl; exact Or.inl rfl
  anti := by
    have h : ∀ a b, tri a b → tri b a → a = b := by unfold tri; decide +kernel
    rintro (x|a) (y|b) p q
    · exact congrArg Sum.inl (le_antisymm p q)
    · exact ((show midPt < x from q).not_ge p).elim
    · exact ((show midPt < y from p).not_ge q).elim
    · exact congrArg Sum.inr (h a b p q)
  lower := by rintro (x|a); exact bot_le; exact midBounds.1.le
  upper := by rintro (x|a); exact le_top; exact midBounds.2

theorem ringTotal : ChainR ringF.r := by
  have h : ∀ a b, tri a b ∨ tri b a := by unfold tri; decide +kernel
  rintro (x|a) (y|b)
  · exact le_total x y
  · exact le_or_gt x midPt
  · exact lt_or_ge midPt y
  · exact h a b

theorem ringFailsTrans : ¬ TransR ringF.r := by
  intro h
  have p : tri 0 1 := by unfold tri; decide
  have q : tri 1 2 := by unfold tri; decide
  exact (by unfold tri; decide : ¬tri 0 2)
    (h (u := .inr 0) (v := .inr 1) (w := .inr 2) p q)

noncomputable def compareMeet (R : Reln X) (x y : X) : X := by
  classical
  exact if R x y then x else y

noncomputable def compareJoin (R : Reln X) (x y : X) : X := by
  classical
  exact if R x y then y else x

theorem chainTrellis (h : Ps R) (k : ChainR R) :
    Trellis R (compareMeet R) (compareJoin R) := by
  refine ⟨h,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro x y
    unfold compareMeet
    split
    · exact h.refl _
    · next p => exact (k x y).resolve_left p
  · intro x y
    unfold compareMeet
    split
    · assumption
    · exact h.refl _
  · intro x y z p q
    unfold compareMeet
    split <;> assumption
  · intro x y
    unfold compareJoin flipR
    split
    · assumption
    · exact h.refl _
  · intro x y
    unfold compareJoin flipR
    split
    · exact h.refl _
    · next p => exact (k x y).resolve_left p
  · intro x y z p q
    unfold compareJoin
    split <;> assumption

noncomputable def ringProj : RingExt → Pt
  | .inl x => x
  | .inr _ => midPt

theorem ringProject : Faithful ringF unitF ringProj := by
  constructor
  · rintro (x|a) (y|b) p
    · exact p
    · exact p
    · exact (show midPt < y from p).le
    · exact le_rfl
  · rintro (x|a)
    · exact ⟨congrArg Sum.inl,Sum.inl.inj⟩
    · exact ⟨fun p ↦ (midBounds.1.ne' p).elim,fun p ↦ nomatch p⟩
  · rintro (x|a)
    · exact ⟨congrArg Sum.inl,Sum.inl.inj⟩
    · exact ⟨fun p ↦ (midBounds.2.ne p).elim,fun p ↦ nomatch p⟩

theorem ringEmbed : Faithful unitF ringF Sum.inl :=
  ⟨fun p ↦ p,fun _ ↦ ⟨Sum.inl.inj,congrArg Sum.inl⟩,fun _ ↦ ⟨Sum.inl.inj,congrArg Sum.inl⟩⟩

noncomputable def ringOp : Op RingExt := transfer ringProj Sum.inl (· * ·)

theorem ringPower (x : RingExt) {n : ℕ} (p : 2 ≤ n) :
    opPow ringF ringOp x n = Sum.inl (ringProj x ^ n) :=
  powersLift (r := ringProj) (f := Sum.inl) (fun _ ↦ rfl) _ _ p

theorem ringLimit : LimitOp ringF ringOp := by
  intro x y hx hy
  have v := (ringProject.interiorPt hx).2
  have u : 0 < ringProj y := lt_of_le_of_ne bot_le (Ne.symm fun p ↦ hy ((ringProject.zero _).mp p))
  obtain ⟨N,hN,k⟩ := smallPowers v u
  refine ⟨N,hN,?_⟩
  intro n hn
  rw [ringPower x (hN.trans hn)]
  have z := k n hn
  cases y with
  | inl y => exact ⟨z.le,fun a ↦ z.ne (Sum.inl.inj a)⟩
  | inr b => exact ⟨z.le,fun a ↦ nomatch a⟩

def claim_54 : Prop :=
  Infinite RingExt ∧ Trellis ringF.r (compareMeet ringF.r) (compareJoin ringF.r) ∧
  ChainR ringF.r ∧ ¬ TransR ringF.r ∧
  (∀ x y : Pt, compareMeet ringF.r (.inl x) (.inl y) = .inl (min x y) ∧
    compareJoin ringF.r (.inl x) (.inl y) = .inl (max x y)) ∧
  Over ringF ringOp ∧
  (∀ x, Inside ringF x → ∀ n, 2 ≤ n → opPow ringF ringOp x n = Sum.inl (ringProj x ^ n)) ∧
  LimitOp ringF ringOp ∧ ArchOp ringF ringOp

theorem prove_claim_54 : claim_54 := by
  have h : Over ringF ringOp := transferOver ringProject ringEmbed prodOver
  have infPt : Infinite Pt := Set.Icc.infinite (show (0:ℝ) < 1 by norm_num)
  refine ⟨Infinite.of_injective (Sum.inl : Pt → RingExt) Sum.inl_injective,
    chainTrellis ringF.ps ringTotal,ringTotal,ringFailsTrans,?_,h,
    fun x _ _ p ↦ ringPower x p,ringLimit,prove_claim_23 _ _ _ h ringLimit⟩
  intro x y
  unfold compareMeet compareJoin
  split
  · next p =>
    have v : x ≤ y := p
    rw [min_eq_left v,max_eq_right v]
    exact ⟨rfl,rfl⟩
  · next p =>
    have v : y ≤ x := le_of_not_ge p
    rw [min_eq_right v,max_eq_left v]
    exact ⟨rfl,rfl⟩

def claim_55 : Prop :=
  ∀ (X : Type) (P : Frame X) (m : Op X) (I : X → X), GlbOp P.r m → InteriorOp P m I →
    Inc P.r P.r I ∧ ClosedOp (Set.range I) m

theorem prove_claim_55 : claim_55 :=
  fun _ _ _ _ k h ↦ ⟨h.increasing k,h.closed⟩

def claim_56 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X) (D : Set X) (u : P.lo ∈ D) (v : P.hi ∈ D)
    (r : X → D) (O : Op D), Trellis P.r m j → Subtrellis D m j →
    Faithful P (subFrame P D u v) r → FixesSet r → Over (subFrame P D u v) O →
    r ∘ Subtype.val = id ∧
    (Adj P (subFrame P D u v) Subtype.val r →
      GoodAdj P (subFrame P D u v) Subtype.val r ∧
      (∀ x y, transfer r Subtype.val O x y = (O (r x) (r y) : X)) ∧ Over P (transfer r Subtype.val O))

theorem prove_claim_56 : claim_56 := by
  intro X P m j D u v r O _ _ f g o
  refine ⟨funext g,fun a ↦ ⟨?_,fun _ _ ↦ rfl,transferOver f inclusionFaithful o⟩⟩
  exact ⟨a,fun x ↦ ⟨x.val,g x⟩,fun x p q ↦ p ((f.zero x).mp q),fun x p q ↦ p ((f.one x).mp q)⟩

def pinned : Set Five := {x | x = 0 ∨ x = 1 ∨ x = 4}

def pinnedFrame : Frame pinned := subFrame five pinned (.inl rfl) (.inr (.inr rfl))

def collapse (x : Five) : Five := if x = 0 then 0 else if x = 4 then 4 else 1

theorem collapse_mem : ∀ x, collapse x ∈ pinned := by
  change ∀ x, collapse x = 0 ∨ collapse x = 1 ∨ collapse x = 4
  decide +kernel

def pin (x : Five) : pinned := ⟨collapse x,collapse_mem x⟩

theorem pinFaith : Faithful five pinnedFrame pin := by
  have h : ∀ x y, five.r x y → five.r (collapse x) (collapse y) := by
    simp only [five,fiveChecked]
    decide +kernel
  have u : ∀ x, collapse x = 0 ↔ x = 0 := by decide +kernel
  have v : ∀ x, collapse x = 4 ↔ x = 4 := by decide +kernel
  exact ⟨fun p ↦ h _ _ p,fun x ↦
    ⟨fun p ↦ (u x).mp (congrArg Subtype.val p),fun p ↦ Subtype.ext ((u x).mpr p)⟩,
    fun x ↦ ⟨fun p ↦ (v x).mp (congrArg Subtype.val p),fun p ↦ Subtype.ext ((v x).mpr p)⟩⟩

def claim_57 : Prop :=
  Subtrellis pinned meetFive joinFive ∧ Faithful five pinnedFrame pin ∧ FixesSet pin ∧
  pin 0 = pinnedFrame.lo ∧ pin 4 = pinnedFrame.hi ∧ (∀ x, core5 x → (pin x).val = 1) ∧
  pinnedFrame.r (pin 1) (pin 3) ∧ ¬ five.r (pin 1).val 3 ∧
    ¬ Adj five pinnedFrame Subtype.val pin

theorem prove_claim_57 : claim_57 := by
  have u : pinnedFrame.r (pin 1) (pin 3) := pinnedFrame.refl _
  have v : ¬ five.r (pin 1).val 3 := by
    change ¬ fiveR 1 3
    unfold fiveR
    decide
  refine ⟨⟨⟨0,.inl rfl⟩,?_,?_⟩,pinFaith,?_,rfl,rfl,?_,u,v,fun k ↦ v ((k.adj _ _).mp u)⟩
  · intro x y hx hy
    unfold meetFive
    split <;> assumption
  · intro x y hx hy
    unfold joinFive
    split <;> assumption
  · rintro ⟨x,h⟩
    apply Subtype.ext
    rcases h with rfl|rfl|rfl <;> rfl
  · rintro x (rfl|rfl|rfl) <;> rfl

abbrev Sixteen := Fin 16

def figBit (x y : Sixteen) : Bool :=
  ((0x8000c800e000b0009800fc00fe80ff00fd80ffc0ffe2fff0ffd8ffccffc6ffff : ℕ) >>> (16*x.val + y.val)) % 2 == 1

def draw16 : Reln Sixteen := fun x y ↦ figBit x y = true

def cell16 (a row col : ℕ) (x y : Sixteen) : Sixteen :=
  ⟨(a >>> (4*((x.val-col)*row + (y.val-col)))) % 16, Nat.mod_lt _ (by decide)⟩

def meet16 : Op Sixteen := cell16
  0xfedcba9876543210eedaea9876543210dddcaa9876543210caccba9876543210beabba9876543210aaaaaa98765432109999999896543210888888887654321077777797765432106666666666543210555555555554005044444444444430003333333333033200222222222200221011111111115001100000000000000000 16 0

def join16 : Op Sixteen := cell16
  0xfffffffffffffffffeefbeeeeeeeeeeefeddfdddddddddddffdcccccccccccccfbfcbbbbbbbbbbbbfedcbaaaaaaaaaaafedcba9979999999fedcba9888888888fedcba7877777777fedcba9876666666fedcba9876556615fedcba9876544664fedcba9876643363fedcba9876663222fedcba9876166211fedcba9876543210 16 0

def table8 : Op Sixteen := cell16
  0xfccccaaaa6666660cbbbbaaaa6666660cbbbbaaaa6666660cbbbbaaaa6666660cbbbbaaaa6666660aaaaaa8886666660aaaaa87776666660aaaaa87776666660aaaaa877766666606666666666222220666666666211111066666666621111106666666662111110666666666211111066666666621111100000000000000000 16 0

def localTables : Fin 3 → Op Sixteen :=
  ![cell16 0x6222220211111021111102111110211111021111100000000 7 0,
    cell16 0xa888687776877768777666666 5 6,
    cell16 0xfccccacbbbbacbbbbacbbbbacbbbbaaaaaaa 6 10]

def frame16 : Frame Sixteen where
  r := draw16
  lo := 0
  hi := 15
  refl := by unfold draw16; decide +kernel
  anti := by unfold draw16; decide +kernel
  lower := by unfold draw16; decide +kernel
  upper := by unfold draw16; decide +kernel

theorem trellis16 : Trellis frame16.r meet16 join16 := by
  refine ⟨frame16.ps,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change ∀ x y, figBit (meet16 x y) x = true
    decide +kernel
  · change ∀ x y, figBit (meet16 x y) y = true
    decide +kernel
  · change ∀ x y z, figBit z x → figBit z y → figBit z (meet16 x y)
    intro x
    fin_cases x <;> decide +kernel
  · change ∀ x y, figBit x (join16 x y) = true
    decide +kernel
  · change ∀ x y, figBit y (join16 x y) = true
    decide +kernel
  · change ∀ x y z, figBit x z → figBit y z → figBit (join16 x y) z
    intro x
    fin_cases x <;> decide +kernel

def cut16 (i : ℕ) : Sixteen :=
  if i = 0 then 0 else if i = 1 then 6 else if i = 2 then 10 else 15

theorem stable16 : StablePoint frame16.r 6 ∧ StablePoint frame16.r 10 := by
  constructor <;> constructor <;>
    simp only [leftForm,rightForm,middleForm,frame16,draw16] <;> decide +kernel

theorem cuts16 : Cuts frame16 3 cut16 := by
  refine ⟨by decide,rfl,rfl,?_,?_,?_⟩
  · intro i a b
    have z : i = 1 ∨ i = 2 := by omega
    rcases z with rfl|rfl
    · exact ⟨⟨by decide,by decide⟩,stable16.1⟩
    · exact ⟨⟨by decide,by decide⟩,stable16.2⟩
  · intro i a
    interval_cases i <;> simp only [StrictR,frame16,draw16] <;> decide +kernel
  · change ∀ x, ∃ i : Fin 3, figBit (cut16 i) x ∧ figBit x (cut16 (i.val+1))
    decide +kernel

def in16 (i : Fin 3) (x : Sixteen) : Bool :=
  figBit (cut16 i) x && figBit x (cut16 (i.val+1))

theorem in16_iff (i : Fin 3) (x : Sixteen) :
    in16 i x = true ↔ x ∈ Pane frame16 cut16 i := Bool.and_eq_true_iff

theorem localClosed :
    ∀ (i : Fin 3) x y, in16 i x → in16 i y → in16 i (localTables i x y) := by
  decide +kernel

def piece16 : LocalOps frame16 cut16 3 :=
  fun i x y ↦ ⟨localTables i x y,(in16_iff i _).mp (localClosed i _ _
    ((in16_iff i _).mpr x.property) ((in16_iff i _).mpr y.property))⟩

theorem tableCheck :
    ∀ (i : Fin 3) x y, in16 i x → in16 i y →
    localTables i x y = table8 x y ∧ localTables i x y = localTables i y x ∧
    (localTables i x y = cut16 i ↔ x = cut16 i ∨ y = cut16 i) ∧
    (localTables i x y = cut16 (i.val+1) ↔ x = cut16 (i.val+1) ∧ y = cut16 (i.val+1)) := by
  intro i
  fin_cases i <;> decide +kernel

theorem localMonotone16 :
    ∀ (i : Fin 3) x y, in16 i x → in16 i y → ∀ a b, in16 i a → in16 i b →
      figBit x a → figBit y b → figBit (localTables i x y) (localTables i a b) := by
  intro i x
  fin_cases i <;> fin_cases x <;> decide +kernel

theorem piece16Over (i : Fin 3) : Over (cuts16.block i) (piece16 i) := by
  have p : ∀ x : Pane frame16 cut16 i, in16 i x := fun x ↦ (in16_iff i _).mpr x.property
  constructor
  · intro x y
    exact Subtype.ext (tableCheck i _ _ (p x) (p y)).2.1
  · intro x y
    simp only [Subtype.ext_iff]
    exact (tableCheck i _ _ (p x) (p y)).2.2.1
  · intro x y
    simp only [Subtype.ext_iff]
    exact (tableCheck i _ _ (p x) (p y)).2.2.2
  · intro x y a b r s
    exact localMonotone16 i x y (p x) (p y) a b (p a) (p b) r s

theorem glued16 : Glued frame16 cut16 piece16 table8 := by
  have z : ∀ x y, x = 0 ∨ y = 0 → table8 x y = 0 := by decide +kernel
  have v : ∀ (i j : Fin 3), i ≠ j → ∀ x y, in16 i x → x ≠ cut16 i → in16 j y → y ≠ cut16 j →
      table8 x y = cut16 ((min i j).val+1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y
  refine ⟨z x y,?_,?_⟩
  · intro i a b
    exact (tableCheck i x y ((in16_iff i _).mpr a.1) ((in16_iff i _).mpr b.1)).1.symm
  · intro i j h a b
    exact v i j h x y ((in16_iff i _).mpr a.1) a.2 ((in16_iff j _).mpr b.1) b.2

def claim_58 : Prop :=
  Trellis frame16.r meet16 join16 ∧
  Inside frame16 6 ∧ StablePoint frame16.r 6 ∧ Inside frame16 10 ∧ StablePoint frame16.r 10 ∧
  (∀ x, ∃ i : Fin 3, x ∈ Pane frame16 cut16 i) ∧
  (∀ i, Over (cuts16.block i) (piece16 i)) ∧
  Glued frame16 cut16 piece16 table8 ∧ Over frame16 table8 ∧
  (∀ (i : Fin 3) (x y : Pane frame16 cut16 i), table8 x y = localTables i x y)

theorem prove_claim_58 : claim_58 := by
  have h := (prove_claim_34 _ _ _ _ _ _ trellis16 cuts16 _ piece16Over).2 _ glued16
  exact ⟨trellis16,⟨by decide,by decide⟩,stable16.1,⟨by decide,by decide⟩,stable16.2,
    cuts16.cover,piece16Over,glued16,h.1,h.2⟩

def claim_59 : Prop :=
  ∀ (X : Type) (P : Frame X), P.dual.dual = P ∧
    (∀ G, Grouping P G ↔ Over P.dual G) ∧ (∀ O, Over P O ↔ Grouping P.dual O) ∧
    (∀ (N : X → X), Negation P N →
      (∀ F, deMorgan N (deMorgan N F) = F) ∧
      (∀ O, Over P O ↔ Grouping P (deMorgan N O)) ∧
      (∀ G, Grouping P G ↔ Over P (deMorgan N G)))

theorem prove_claim_59 : claim_59 := by
  intro X P
  refine ⟨rfl,fun _ ↦ ⟨Grouping.dual,groupFromDual⟩,fun _ ↦ ⟨Over.dual,overFromDual⟩,?_⟩
  intro N h
  have u : ∀ F, deMorgan N (deMorgan N F) = F := by
    intro F
    funext x y
    unfold deMorgan
    rw [h.inv,h.inv,h.inv]
  have t := prove_claim_3 X P N h
  refine ⟨u,fun O ↦ ⟨t.1 O,?_⟩,fun G ↦ ⟨t.2 G,?_⟩⟩
  · intro l
    simpa only [u] using t.2 _ l
  · intro l
    simpa only [u] using t.1 _ l

def claim_60 : Prop :=
  ∀ (X : Type) (P : Frame X) (G : Op X) (h : Grouping P G),
    TransR (classFrame P).r ∧ Grouping (classFrame P) (classOp P.ps h.mono)

theorem prove_claim_60 : claim_60 := by
  intro X P G h
  refine ⟨classTrans _,?_,?_,?_,classMono P.ps h.mono⟩
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b => exact congrArg (cls P.r) (h.symm a b)
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b =>
      change cls P.r (G a b) = cls P.r P.lo ↔ cls P.r a = cls P.r P.lo ∧ cls P.r b = cls P.r P.lo
      rw [cls_lo,cls_lo,cls_lo,h.zero]
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b =>
      change cls P.r (G a b) = cls P.r P.hi ↔ cls P.r a = cls P.r P.hi ∨ cls P.r b = cls P.r P.hi
      rw [cls_hi,cls_hi,cls_hi,h.one]

def claim_61 : Prop :=
  ∀ (X : Type) (P : Frame X) (T S : Op X), NormOp P T → PositiveT P T → CoNormOp P S →
    ∀ (n : ℕ), 2 ≤ n → ∀ (G : Fin n → Op X) (w : Fin n → X),
      (∀ i, Grouping P (G i)) → extendS P.dual T w = P.lo →
      Grouping P (weighted P.dual T S w G)

theorem prove_claim_61 : claim_61 := by
  intro X P T S h k l n hn G w u v
  exact groupFromDual (prove_claim_8 X P.dual S T l h k n hn G w (fun i ↦ (u i).dual) v)

def claim_62 : Prop :=
  ∀ (X : Type) (P : Frame X) (r : X ≃ X) (G : Op X),
    Automorph P r → Grouping P G → Grouping P (conjugateOp r G)

theorem prove_claim_62 : claim_62 :=
  fun X P r G h k ↦ groupFromDual (prove_claim_9 X P.dual r G (fun x y ↦ h y x) k.dual)

theorem Faithful.dual {f : X → Y} (h : Faithful P Q f) : Faithful P.dual Q.dual f :=
  ⟨fun a ↦ h.mono a,h.one,h.zero⟩

def claim_63 : Prop :=
  ∀ (X Y : Type) (P : Frame X) (Q : Frame Y) (d : X → Y) (g : Y → X) (G : Op Y),
    Grouping Q G →
    (Faithful P Q d → Faithful Q P g → Grouping P (transfer d g G)) ∧
    (GoodAdj P Q g d → Grouping P (transfer d g G) ∧ Function.Injective g ∧
      (∀ u v, transfer d g G (g u) (g v) = g (G u v)) ∧
      (∀ x y, d (transfer d g G x y) = G (d x) (d y)))

theorem prove_claim_63 : claim_63 := by
  intro X Y P Q d g G k
  have w : Faithful P Q d → Faithful Q P g → Grouping P (transfer d g G) :=
    fun u v ↦ groupFromDual (transferOver u.dual v.dual k.dual)
  refine ⟨w,fun h ↦ ⟨w h.first h.second,h.embed,?_,fun x y ↦ h.retract (G (d x) (d y))⟩⟩
  intro x y
  unfold transfer
  rw [h.retract,h.retract]

theorem Trellis.flipOrder (h : Trellis R m j) : Trellis (flipR R) j m :=
  ⟨h.toPs.flip,h.join,h.meet⟩

def claim_64 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X) (n : ℕ) (e : ℕ → X),
    Trellis P.r m j → ∀ (h : Cuts P.dual n e) (L : LocalOps P.dual e n),
      (∀ i, Grouping (h.block i).dual (L i)) →
      (∃! G, Glued P.dual e L G) ∧
      (∀ G, Glued P.dual e L G → Grouping P G ∧
        ∀ (i : Fin n) (x y : Pane P.dual e i), G x y = (L i x y).val)

theorem prove_claim_64 : claim_64 := by
  intro X P m j n e t h L k
  have u := prove_claim_34 X P.dual j m n e t.flipOrder h L (fun i ↦ overFromDual (k i))
  exact ⟨u.1,fun G v ↦ ⟨groupFromDual (u.2 G v).1,(u.2 G v).2⟩⟩

def claim_65 : Prop :=
  ∀ (X : Type) (P : Frame X) (S : Op X), CoNormOp P S → PositiveS P S →
    ∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → X, extendS P S w = P.hi → ∃ i, w i = P.hi

theorem prove_claim_65 : claim_65 :=
  fun _ _ _ h k _ hn w ↦ (sumOne h k (by omega) w).mp

def claim_66 : Prop :=
  ∀ (X : Type) (P : Frame X) (r : X ≃ X), Automorph P r → r P.lo = P.lo ∧ r P.hi = P.hi

theorem prove_claim_66 : claim_66 := fun _ _ _ h ↦ ⟨h.left,h.right⟩

def claim_67 : Prop :=
  ∀ (X : Type) (P : Frame X) (O : Op X), Over P O → O P.lo P.lo = P.lo ∧ O P.hi P.hi = P.hi

theorem prove_claim_67 : claim_67 := fun _ _ _ h ↦ ⟨h.leftZero _,h.topPair⟩

def claim_68 : Prop :=
  ∀ (X : Type) (P : Frame X) (O : Op X), Over P O → ArchOp P O → TransR P.r → ChainR P.r →
    ∀ x, Inside P x →
      StrictR P.r (opPow P O x 2) x ∧
      (∀ n, 1 ≤ n → P.r (opPow P O x (n+1)) (opPow P O x n)) ∧
      (∀ n, 1 ≤ n → StrictR P.r (opPow P O x n) P.hi)

theorem prove_claim_68 : claim_68 := by
  intro X P O h k t c x u
  have p := h.fall t c k u
  exact ⟨p,fun _ v ↦ h.downStep p.1 v,
    fun _ v ↦ P.beforeStrict t (h.down t p.1 le_rfl v) ⟨P.upper x,u.2⟩⟩

def claim_69 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X) (n : ℕ) (e : ℕ → X), Trellis P.r m j →
    Cuts P n e →
    (∀ i k, i < k → k ≤ n → StrictR P.r (e i) (e k)) ∧
    (∀ i k : Fin n, i.val + 1 = k.val → Pane P e i ∩ Pane P e k = {e k}) ∧
    (∀ i k : Fin n, i.val + 1 < k.val → Pane P e i ∩ Pane P e k = ∅)

theorem prove_claim_69 : claim_69 := by
  intro X P m j n e _ h
  refine ⟨fun _ _ ↦ h.strictChain,?_,?_⟩
  · intro i k a
    ext x
    constructor
    · rintro ⟨p,q⟩
      have w := p.2
      rw [a] at w
      exact P.anti w q.1
    · rintro (rfl : x = e k)
      have v := (h.tip i).1
      rw [a] at v
      exact ⟨v,(h.block k).lo.property⟩
  · intro i k a
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨p,q⟩
    have z := h.strictChain a k.isLt.le
    have r := (h.stable k.isLt.le).right q.1 p.2
    exact z.2 (P.anti z.1 r)

def claim_70 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X) (n : ℕ) (e : ℕ → X),
    Trellis P.r m j → ∀ (h : Cuts P n e) (L : LocalOps P e n), (∀ i, Over (h.block i) (L i)) →
    ∀ O, Glued P e L O → ∀ (i j : Fin n) x y, x ∈ Band P e i → y ∈ Band P e j →
      O x y ∈ Band P e (min i j : Fin n)

theorem prove_claim_70 : claim_70 :=
  fun _ _ _ _ _ _ _ h _ k _ u i j _ _ ↦ u.band h k (i := i) (j := j)

def firstChain : Fin 3 → Five := ![0,1,2]
def secondChain : Fin 3 → Five := ![2,3,4]

def claim_71 : Prop :=
  Over (normalFrame (Fin 3)) min ∧
    (∀ x, (five.r x 2 ↔ ∃ i, firstChain i = x) ∧ (five.r 2 x ↔ ∃ i, secondChain i = x)) ∧
    (∀ i j, (five.r (firstChain i) (firstChain j) ↔ i ≤ j) ∧
      (five.r (secondChain i) (secondChain j) ↔ i ≤ j) ∧
      meetFive (firstChain i) (firstChain j) = firstChain (min i j) ∧
      meetFive (secondChain i) (secondChain j) = secondChain (min i j)) ∧
    ¬ (five.r 1 2 ∧ five.r 3 2) ∧ ¬ (five.r 2 1 ∧ five.r 2 3) ∧
    ¬ StablePoint five.r 2 ∧
    (∀ F : Op Five, F 1 3 = meetFive 1 3 → F 2 3 = meetFive 2 3 → ¬ Over five F)

theorem prove_claim_71 : claim_71 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [overForm,Com,incForm,normalFrame]
    decide +kernel
  · simp only [five,fiveChecked]
    decide +kernel
  · simp only [five,fiveChecked]
    decide +kernel
  · simp only [five,fiveChecked]
    decide +kernel
  · simp only [five,fiveChecked]
    decide +kernel
  · rw [(prove_claim_40 2).2.2.2]
    decide
  · intro F a b h
    have z := h.mono prove_claim_39.1 (five.refl 3)
    rw [a,b] at z
    exact (by change ¬ fiveR 3 2; unfold fiveR; decide : ¬ five.r 3 2) z

def claim_72 : Prop :=
  ∀ (X : Type) (P : Frame X) (S G : Op X), CoNormOp P S →
    ((Grouping P G ∧ Migrates G S S) ↔
      PositiveS P S ∧ ∃ f, Faithful P P f ∧ Factors G S f) ∧
    (Grouping P G ∧ Migrates G S S →
      (∃! f, Faithful P P f ∧ Factors G S f) ∧
      ∀ f, Faithful P P f → Factors G S f → ∀ x, f x = G P.lo x)

theorem prove_claim_72 : claim_72 := by
  intro X P S G h
  have k := prove_claim_12 X P.dual S G h
  have v : ∀ f, Faithful P P f ↔ Faithful P.dual P.dual f :=
    fun _ ↦ ⟨Faithful.dual,fun p ↦ p.dual⟩
  simp only [(prove_claim_59 X P).2.1 G,show PositiveS P S = PositiveT P.dual S from rfl]
  constructor
  · exact k.1.trans (and_congr_right' (exists_congr fun f ↦ and_congr_left' (v f).symm))
  · intro a
    obtain ⟨⟨f,p,u⟩,w⟩ := k.2 a
    exact ⟨⟨f,⟨p.1.dual,p.2⟩,fun b q ↦ u b ⟨q.1.dual,q.2⟩⟩,fun g q ↦ w g q.dual⟩

def claim_73 : Prop :=
  ∀ (X : Type) (P : Frame X) (G : Op X), Grouping P G →
    (CancelLaw P.dual G ↔ ∀ x, x ≠ P.hi → Function.Injective (G x)) ∧
    (CancelLaw P.dual G → StrictOp P.dual G) ∧
    (LimitOp P.dual G → ArchOp P.dual G) ∧
    (TransR P.r → ChainR P.r → ArchOp P.dual G → LimitOp P.dual G) ∧
    (ArchOp P.dual G → ∀ x, G x x = x ↔ x = P.lo ∨ x = P.hi)

theorem prove_claim_73 : claim_73 := by
  intro X P G h
  have v := prove_claim_19 X P.dual G h.dual
  refine ⟨v.1,v.2.1,prove_claim_23 _ _ _ h.dual,?_,?_⟩
  · intro t c p
    exact prove_claim_24 _ _ _ h.dual p (fun a b ↦ t b a) (fun x y ↦ c y x)
  · intro p x
    exact (prove_claim_25 _ _ _ h.dual p x).trans or_comm

def claim_74 : Prop :=
  ∀ (X : Type) [Fintype X] (P : Frame X), 2 < Fintype.card X →
    ∀ G, Grouping P G → ¬ CancelLaw P.dual G ∧ ¬ LimitOp P.dual G

theorem prove_claim_74 : claim_74 :=
  fun X _ P k G h ↦ ⟨prove_claim_20 X P.dual k G h.dual,prove_claim_26 X P.dual k G h.dual⟩

def claim_75 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j G : Op X), Trellis P.r m j →
    Grouping P G → IdemOp G → IdentityAt G P.lo → G = j ∧ IsLatticeFor P.r m j

theorem prove_claim_75 : claim_75 := by
  intro X P m j G t h u v
  have e := (prove_claim_18 X P.dual j m G t.flipOrder h.dual u v).1
  obtain rfl := e
  have r : TransR (flipR P.r) := t.join.monoTrans t.toPs.flip h.dual.mono
  exact ⟨rfl,t.asLattice (fun p q ↦ r q p)⟩

def claim_76 : Prop :=
  ∀ (X : Type) (P : Frame X) (S : Op X), CoNormOp P S → PositiveS P S →
    Grouping P S ∧ powerHom P.dual S S 2

theorem prove_claim_76 : claim_76 := by
  intro X P S h p
  have r := prove_claim_17 X P.dual S h p
  exact ⟨groupFromDual r.1,r.2⟩

def claim_77 : Prop :=
  ∀ (X : Type) (P : Frame X) (m j : Op X), Trellis P.r m j →
    (¬TransR P.r → ¬Assoc m ∧ ¬Assoc j ∧ ¬Increasing P.r m ∧ ¬Increasing P.r j)

theorem prove_claim_77 : claim_77 := by
  intro X P m j h k
  have u := prove_claim_1 X P.r m j h
  refine ⟨fun a ↦ k (u.1.mpr a),fun a ↦ k (u.2.1.mpr a),
    fun a ↦ k (h.meet.monoTrans P.ps a),?_⟩
  intro a
  have v : TransR (flipR P.r) := h.join.monoTrans P.ps.flip (fun p q ↦ a p q)
  exact k (fun p q ↦ v q p)

end Audit.A5214
