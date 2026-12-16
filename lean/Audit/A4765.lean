import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765

open Set
open scoped Classical

variable {L : Type} [Lattice L]

abbrev Bin (L : Type) := L → L → L

def pseudo {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, T ⊥ x = ⊥) ∧ (∀ x, Monotone (T x)) ∧ ∀ x y, T x y = T y x

def tnorm {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, Monotone (T x)) ∧ (∀ x y, T x y = T y x) ∧
    ∀ x y z, T (T x y) z = T x (T y z)

def joins (T : Bin L) := ∀ x y z, T x (y ⊔ z) = T x y ⊔ T x z

def leftC {X : Type} [CompleteLattice X] (T : Bin X) :=
  ∀ x (S : Set X), S.Nonempty → T x (sSup S) = sSup (T x '' S)

theorem toPseudo [BoundedOrder L] {T : Bin L} (h : tnorm T) : pseudo T := by
  refine ⟨h.1,fun x => le_bot_iff.mp ?_,h.2.1,h.2.2.1⟩
  exact (h.2.1 ⊥ (show x ≤ ⊤ from le_top)).trans
    ((h.2.2.1 _ _).le.trans (h.1 ⊥).le)

theorem pseudo.infBound [BoundedOrder L] {T : Bin L} (h : pseudo T) (x y : L) :
    T x y ≤ x ⊓ y := by
  have le (x y : L) : T x y ≤ x :=
    (h.2.2.1 x (show y ≤ ⊤ from le_top)).trans ((h.2.2.2 _ _).le.trans (h.1 x).le)
  exact le_inf (le _ _) ((h.2.2.2 _ _).le.trans (le _ _))

variable {X : Type} [CompleteLattice X]

theorem leftC.joins {T : Bin X} (h : leftC T) : joins T := by
  intro x y z
  simpa using h x {y,z} (by simp)

theorem finiteLeft [Finite X] {T : Bin X} (h : joins T) : leftC T := by
  intro x S hn
  have fin : S.Finite := S.toFinite
  induction S,fin using Set.Finite.induction_on with
  | empty => simp at hn
  | @insert a S _ _ ih =>
    rcases S.eq_empty_or_nonempty with z|p
    · simp [z]
    · rw [sSup_insert,h x,ih p,image_insert_eq,sSup_insert]

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q

def completeJ (q : X) := ∀ S : Set X, sSup S = q → q ∈ S
noncomputable def weakT [BoundedOrder L] (x y : L) : L :=
  if x = ⊤ then y else if y = ⊤ then x else ⊥

theorem weak_tnorm (L : Type) [Lattice L] [BoundedOrder L] : tnorm (weakT (L:=L)) := by
  refine ⟨by simp [weakT],?_,?_,?_⟩
  · intro x y z e
    by_cases hx : x = ⊤
    · simpa [weakT,hx] using e
    by_cases hy : y = ⊤
    · have hz := top_unique (hy ▸ e : ⊤ ≤ z)
      simp [weakT,hx,hy,hz]
    · simp [weakT,hx,hy]
  · intro x y
    by_cases a : x = ⊤ <;> by_cases c : y = ⊤ <;> simp [weakT,a,c]
  · intro x y z
    by_cases a : x = ⊤
    · simp [weakT,a]
    by_cases c : y = ⊤
    · simp [weakT,a,c]
    by_cases p : z = ⊤
    · simp [weakT,a,c,p]; exact Eq.symm
    have n : (⊥ : L) ≠ ⊤ := fun e => a (top_unique (e ▸ bot_le : ⊤ ≤ x))
    simp [weakT,a,c,p,n]

theorem weakest [BoundedOrder L] (V : Bin L) (v : tnorm V) (x y : L) : weakT x y ≤ V x y := by
  by_cases a : x = ⊤
  · rw [a,v.1,(weak_tnorm L).1]
  by_cases c : y = ⊤
  · rw [c,v.2.2.1,v.1,(weak_tnorm L).2.2.1,(weak_tnorm L).1]
  simp [weakT,a,c]

theorem meetTN (L : Type) [Lattice L] [BoundedOrder L] :
    tnorm (fun a b : L => a ⊓ b) :=
  ⟨top_inf_eq,fun x _ _ e => inf_le_inf_left x e,inf_comm,inf_assoc⟩

def subnorm (T : Bin L) :=
  (∀ x, Monotone (T x)) ∧ (∀ x y, T x y = T y x) ∧
    (∀ x y z, T (T x y) z = T x (T y z)) ∧ ∀ x y, T x y ≤ x ⊓ y

def strong [OrderTop L] (T : Bin L) := subnorm T ∧ T ⊤ ⊤ = ⊤

def annihilates [OrderBot L] (T : Bin L) := ∀ y, T ⊥ y = ⊥

def leftT (T : Bin X) := tnorm T ∧ leftC T
def leftSub (T : Bin X) := subnorm T ∧ leftC T

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (T : Bin L), tnorm T →
    (∀ x, T x ⊤ = x) ∧ (∀ x y, T x y = T y x) ∧
    (∀ x y z, T (T x y) z = T x (T y z)) ∧ (∀ y, Monotone (fun x => T x y)) ∧
    (∀ x, Monotone (T x)) ∧ annihilates T ∧ (∀ x, T x ⊥ = ⊥) ∧ ∀ x y, T x y ≤ x ⊓ y

theorem prove_claim_1 : claim_1 := by
  intro L _ _ T t
  have p := toPseudo t
  exact ⟨fun x => (t.2.2.1 _ _).trans (t.1 x),t.2.2.1,t.2.2.2,
    fun y a b l => (t.2.2.1 _ _).le.trans ((t.2.1 y l).trans (t.2.2.1 _ _).le),
    t.2.1,p.2.1,fun _ => (t.2.2.1 _ _).trans (p.2.1 _),p.infBound⟩

def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L], tnorm (fun x y : L => x ⊓ y) ∧
    tnorm (weakT (L:=L)) ∧ ∀ T : Bin L, tnorm T → ∀ x y, weakT x y ≤ T x y ∧ T x y ≤ x ⊓ y

theorem prove_claim_2 : claim_2 :=
  fun _ _ _ => ⟨meetTN _,weak_tnorm _,fun T t x y => ⟨weakest T t x y,(toPseudo t).infBound x y⟩⟩

def claim_3 : Prop := ∀ (X : Type) [CompleteLattice X] (q : X), completeJ q → J q

theorem prove_claim_3 : claim_3 := by
  intro X _ q h x y e
  simpa [eq_comm (a:=q)] using h {x,y} (by simpa)

theorem sub_of_t [BoundedOrder L] {T : Bin L} (t : tnorm T) : subnorm T :=
  ⟨t.2.1,t.2.2.1,t.2.2.2,(toPseudo t).infBound⟩

def claim_4 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] (T : Bin L),
  (tnorm T → strong T) ∧ (tnorm T ∨ subnorm T → annihilates T) ∧
  annihilates (fun x y : L => x ⊓ y)

theorem prove_claim_4 : claim_4 := by
  intro L _ _ T
  refine ⟨fun t => ⟨sub_of_t t,t.1 _⟩,?_,fun _ => bot_inf_eq _⟩
  intro h y
  have s := h.elim sub_of_t id
  exact le_bot_iff.mp ((s.2.2.2 _ _).trans inf_le_left)

def coreMap (f : X → X) :=
  (∀ x, f x ≤ x) ∧ (∀ x, f (f x) = f x) ∧
    ∀ S : Set X, S.Nonempty → f (sSup S) = sSup (f '' S)

def inMeet (f : X → X) (x y : X) := sSup (range f ∩ Iic (x ⊓ y))

def joinInfOnImage (f : X → X) :=
  (∀ S : Set X, S ⊆ range f → sSup S ∈ range f) ∧
  ∀ x ∈ range f, ∀ S : Set X, S ⊆ range f → S.Nonempty →
    inMeet f x (sSup S) = sSup (inMeet f x '' S)

def weakF (f : X → X) := coreMap f ∧ joinInfOnImage f
def fullF (f : X → X) := weakF f ∧ f ⊤ = ⊤
def induced (f : X → X) (x y : X) := inMeet f (f x) (f y)

variable {f : X → X}

theorem coreMap.mono (h : coreMap f) : Monotone f := by
  intro x y e
  have u : f (x ⊔ y) = f x ⊔ f y := by simpa using h.2.2 {x,y} (by simp)
  rw [sup_eq_right.mpr e] at u
  exact le_sup_left.trans u.ge

theorem coreMap.mem (h : coreMap f) (x : X) : x ∈ range f ↔ f x = x :=
  ⟨by rintro ⟨z,rfl⟩;exact h.2.1 z,fun v => ⟨x,v⟩⟩

theorem coreMap.closed (h : coreMap f) : ∀ S : Set X, S ⊆ range f → sSup S ∈ range f := by
  refine fun S a => (h.mem _).mpr (le_antisymm (h.1 _) (sSup_le ?_))
  exact fun x hx => ((h.mem x).mp (a hx)).ge.trans (h.mono (le_sSup hx))

theorem coreMap.glb (h : coreMap f) (x y : X) :
    IsGreatest (range f ∩ Iic (x ⊓ y)) (f (x ⊓ y)) :=
  ⟨⟨mem_range_self _,h.1 _⟩,fun z hz => ((h.mem z).mp hz.1).ge.trans (h.mono hz.2)⟩

theorem coreMap.meet (h : coreMap f) (x y : X) : inMeet f x y = f (x ⊓ y) :=
  (h.glb x y).csSup_eq

theorem coreMap.prod (h : coreMap f) (x y : X) : induced f x y = f (x ⊓ y) := by
  rw [induced,h.meet]
  refine le_antisymm (h.mono (inf_le_inf (h.1 x) (h.1 y))) ?_
  exact (h.2.1 _).ge.trans (h.mono (le_inf (h.mono inf_le_left) (h.mono inf_le_right)))

theorem coreMap.reduce (h : coreMap f) (x y : X) : f (f x ⊓ y) = f (x ⊓ y) := by
  refine le_antisymm (h.mono (inf_le_inf_right _ (h.1 x))) ?_
  exact (h.2.1 _).ge.trans (h.mono (le_inf (h.mono inf_le_left) ((h.1 _).trans inf_le_right)))

def claim_5 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (f : X → X), weakF f ∨ fullF f →
    Monotone f ∧ range f = {x | f x = x} ∧ (∀ x ∈ range f, ∀ y ∈ range f, x ⊔ y ∈ range f) ∧
    ∀ x y : X, IsGreatest (range f ∩ Iic (f x ⊓ f y)) (induced f x y)

theorem prove_claim_5 : claim_5 := by
  intro X _ f t
  have h := (t.elim id And.left).1
  refine ⟨h.mono,Set.ext (h.mem),?_,fun _ _ => ?_⟩
  · intro x hx y hy
    simpa using h.closed {x,y} (insert_subset hx (singleton_subset_iff.mpr hy))
  · rw [induced,h.meet]
    exact h.glb _ _

theorem coreMap.sub (h : coreMap f) : subnorm (induced f) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y z e
    rw [h.prod,h.prod]
    exact h.mono (inf_le_inf_left _ e)
  · intro x y
    rw [h.prod,h.prod,inf_comm]
  · intro x y z
    simp only [h.prod,h.reduce]
    rw [inf_comm x (f (y ⊓ z)),h.reduce,inf_comm (y ⊓ z),inf_assoc]
  · intro x y
    rw [h.prod]
    exact h.1 _

def claim_6 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (f : X → X), weakF f → leftSub (induced f)

theorem prove_claim_6 : claim_6 := by
  intro X _ f h
  refine ⟨h.1.sub,?_⟩
  intro a S n
  unfold induced
  rw [h.1.2.2 S n,h.2.2 _ (mem_range_self a) _ (image_subset_range _ _) (n.image f),image_image]

def claim_7 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (f : X → X), fullF f → strong (induced f)

theorem prove_claim_7 : claim_7 := by
  intro X _ f h
  exact ⟨h.1.1.sub,(h.1.1.prod _ _).trans (by rw [inf_idem,h.2])⟩

noncomputable def unitize [OrderTop L] (T : Bin L) (x y : L) : L :=
  if x = ⊤ then y else if y = ⊤ then x else T x y

theorem unitize_bound [OrderTop L] {T : Bin L} (h : subnorm T) (x y : L) : unitize T x y ≤ x := by
  by_cases a : x = ⊤
  · rw [a];exact le_top
  by_cases b : y = ⊤
  · simp [unitize,a,b]
  simpa [unitize,a,b] using (h.2.2.2 x y).trans inf_le_left

theorem unitize_norm [BoundedOrder L] {T : Bin L} (h : subnorm T) : tnorm (unitize T) := by
  have rt (x : L) : unitize T x ⊤ = x := by
    unfold unitize
    split <;> simp_all only [↓reduceIte]
  refine ⟨fun x => by simp [unitize],?_,?_,?_⟩
  · intro x y z e
    by_cases a : x = ⊤
    · simpa [unitize,a] using e
    by_cases c : z = ⊤
    · rw [c,rt]
      exact unitize_bound h _ _
    have b : y ≠ ⊤ := fun j => c (top_unique (j.ge.trans e))
    simpa [unitize,a,b,c] using h.1 x e
  · intro x y
    by_cases a : x = ⊤
    · rw [a,rt];simp [unitize]
    by_cases b : y = ⊤
    · rw [b,rt];simp [unitize]
    simpa [unitize,a,b] using h.2.1 x y
  · intro x y z
    by_cases a : x = ⊤
    · simp [unitize,a]
    by_cases b : y = ⊤
    · rw [b,rt];simp [unitize]
    by_cases c : z = ⊤
    · rw [c,rt,rt]
    have u : T x y ≠ ⊤ := fun e => a (top_unique (e.ge.trans ((h.2.2.2 x y).trans inf_le_left)))
    have v : T y z ≠ ⊤ := fun e => b (top_unique (e.ge.trans ((h.2.2.2 y z).trans inf_le_left)))
    simpa [unitize,a,b,c,u,v] using h.2.2.1 x y z

theorem unitize_left (j : completeJ (⊤ : X)) {T : Bin X} (h : leftSub T) : leftT (unitize T) := by
  have p := unitize_norm h.1
  refine ⟨p,?_⟩
  intro x S n
  by_cases m : sSup S = ⊤
  · exact le_antisymm (le_sSup (mem_image_of_mem _ (m.symm ▸ j S m : sSup S ∈ S)))
      (sSup_le (by rintro _ ⟨z,hz,rfl⟩;exact p.2.1 x (le_sSup hz)))
  by_cases l : x = ⊤
  · simp [l,p.1]
  have e : unitize T x '' S = T x '' S := by
    apply Set.image_congr
    intro z hz
    have q : z ≠ ⊤ := fun a => m (top_unique (a.ge.trans (le_sSup hz)))
    simp [unitize,l,q]
  rw [e,← h.2 _ _ n]
  simp [unitize,m,l]

def claim_8 : Prop :=
  ∀ (X : Type) [CompleteLattice X], completeJ (⊤ : X) →
    ∀ f : X → X, fullF f → leftT (unitize (induced f))

theorem prove_claim_8 : claim_8 :=
  fun X _ j f h => unitize_left j (prove_claim_6 X f h.1)

def claim_9 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (f : X → X), fullF f →
    ∀ x : X, unitize (induced f) x x = x ↔ x ∈ range f

theorem prove_claim_9 : claim_9 := by
  intro X _ f h x
  rw [h.1.1.mem]
  by_cases a : x = ⊤
  · simp [unitize,a,h.2]
  · simp [unitize,a,h.1.1.prod]

theorem coreMap.weak (h : coreMap f) (c : leftC (fun x y => f (x ⊓ y))) : weakF f := by
  refine ⟨h,h.closed,?_⟩
  intro x _ S _ n
  simp only [h.meet]
  exact c x S n

theorem coreMap.byRange (h : coreMap f) (g : ∀ x ∈ range f, ∀ y ∈ range f, x ≤ y ∨ y ≤ x) : weakF f := by
  refine ⟨h,h.closed,?_⟩
  intro x hx S hs n
  apply le_antisymm _ (sSup_le ?_)
  · by_cases b : ∃ y ∈ S, x ≤ y
    · obtain ⟨y,hy,l⟩ := b
      have p : x ≤ sSup S := l.trans (le_sSup hy)
      apply le_trans _ (le_sSup (mem_image_of_mem (inMeet f x) hy))
      rw [h.meet,h.meet,inf_eq_left.mpr p,inf_eq_left.mpr l]
    · apply le_trans _ (sSup_le_sSup (s:=S) (t:=inMeet f x '' S) ?_)
      · rw [h.meet]
        exact (h.1 _).trans inf_le_right
      intro y hy
      have e := (g x hx _ (hs hy)).resolve_left (fun t => b ⟨y,hy,t⟩)
      exact ⟨y,hy,by rw [h.meet,inf_eq_right.mpr e,(h.mem y).mp (hs hy)]⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [h.meet,h.meet]
    exact h.mono (inf_le_inf_left _ (le_sSup hy))

noncomputable def twoPoint (x : X) : X := if x = ⊤ then ⊤ else ⊥

theorem deltaCore (j : completeJ (⊤ : X)) : coreMap (twoPoint (X:=X)) := by
  have s : twoPoint (⊤ : X) = ⊤ := ite_eq_left rfl
  have b : twoPoint (⊥ : X) = ⊥ := by
    by_cases e : (⊥ : X) = ⊤
    · rw [e,s]
    · exact ite_eq_right e
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · by_cases e : x = ⊤
    · rw [e];exact le_top
    · simp [twoPoint,e]
  · unfold twoPoint at *
    split <;> assumption
  intro S _
  by_cases t : sSup S = ⊤
  · rw [t,s]
    exact (top_unique (s.ge.trans (le_sSup (mem_image_of_mem twoPoint (j S t))))).symm
  rw [twoPoint,ite_eq_right t]
  refine (le_bot_iff.mp (sSup_le ?_)).symm
  rintro _ ⟨x,hx,rfl⟩
  have e : x ≠ ⊤ := fun k => t (top_unique (k.ge.trans (le_sSup hx)))
  simp [twoPoint,e]

theorem deltaFull (j : completeJ (⊤ : X)) : fullF (twoPoint (X:=X)) := by
  refine ⟨(deltaCore j).byRange ?_,ite_eq_left rfl⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  by_cases e : x = ⊤ <;> simp [twoPoint,e]

def claim_10 : Prop :=
  ∀ (X : Type) [CompleteLattice X], completeJ (⊤ : X) →
    fullF (twoPoint (X:=X)) ∧ ∃ f : X → X, fullF f ∧ leftT (unitize (induced f))

theorem prove_claim_10 : claim_10 := by
  intro X _ j
  exact ⟨deltaFull j,twoPoint,deltaFull j,prove_claim_8 _ j _ (deltaFull j)⟩

def claim_11 : Prop :=
  ∀ (X : Type) [CompleteLattice X], leftC (fun x y : X => x ⊓ y) → fullF (id : X → X)

theorem prove_claim_11 : claim_11 := by
  intro X _ c
  have h : coreMap (id : X → X) := ⟨fun _ => le_rfl,fun _ => rfl,fun _ _ => by simp⟩
  exact ⟨h.weak c,rfl⟩

def claim_12 : Prop :=
  ∀ (X : Type) [CompleteLattice X], weakF (fun _ : X => (⊥ : X)) ∧
    ∀ f : X → X, weakF f → (fun _ : X => (⊥ : X)) ≤ f

theorem prove_claim_12 : claim_12 := by
  intro X _
  have h : coreMap (fun _ : X => (⊥ : X)) := by
    refine ⟨fun _ => bot_le,fun _ => rfl,?_⟩
    intro S h
    simp [h.image_const]
  exact ⟨h.byRange (by rintro _ ⟨_,rfl⟩ _ ⟨_,rfl⟩;exact Or.inl le_rfl),fun _ _ _ => bot_le⟩

def claim_13 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (T : Bin L), strong T ∧ ¬tnorm T

theorem prove_claim_13 : claim_13 := by
  let T := fun x y : Fin 3 => if x = 2 ∧ y = 2 then (2 : Fin 3) else 0
  refine ⟨Fin 3,inferInstance,inferInstance,T,⟨⟨?_,?_,?_,?_⟩,rfl⟩,?_⟩
  · have e : ∀ x y z, y ≤ z → T x y ≤ T x z := by unfold T;decide +kernel
    exact fun x _ _ k => e x _ _ k
  · unfold T;decide +kernel
  · unfold T;decide +kernel
  · unfold T;decide +kernel
  · intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (h.1 1)

structure Chart (n : ℕ) where
  base : Fin n
  peak : Fin n
  le : Fin n → Fin n → Bool
  j : Bin (Fin n)
  m : Bin (Fin n)
  single : ∀ x, le x x ∧ le base x ∧ le x peak
  pairs : ∀ x y, (le x y → le y x → x = y) ∧
    le x (j x y) ∧ le y (j x y) ∧ le (m x y) x ∧ le (m x y) y
  trans : ∀ x y z, le x y → le y z → le x z
  upper : ∀ x y z, le x z → le y z → le (j x y) z
  lower : ∀ x y z, le x y → le x z → le x (m y z)

variable {N : ℕ}

structure Dot (C : Chart N) where
  id : Fin N
  deriving DecidableEq

variable {C : Chart N}

theorem dot_inj : Function.Injective (Dot.id (C:=C)) := by rintro ⟨x⟩ ⟨y⟩ e;cases e;rfl

instance chartLat : Lattice (Dot C) where
  le x y := C.le x.id y.id
  le_refl x := (C.single _).1
  le_trans _ _ _ := C.trans _ _ _
  le_antisymm _ _ h g := dot_inj ((C.pairs _ _).1 h g)
  sup x y := ⟨C.j x.id y.id⟩
  le_sup_left _ _ := (C.pairs _ _).2.1
  le_sup_right _ _ := (C.pairs _ _).2.2.1
  sup_le _ _ _ := C.upper _ _ _
  inf x y := ⟨C.m x.id y.id⟩
  inf_le_left _ _ := (C.pairs _ _).2.2.2.1
  inf_le_right _ _ := (C.pairs _ _).2.2.2.2
  le_inf _ _ _ := C.lower _ _ _

instance chartBounds : BoundedOrder (Dot C) where
  top := ⟨C.peak⟩
  bot := ⟨C.base⟩
  le_top _ := (C.single _).2.2
  bot_le _ := (C.single _).2.1

instance chartFinite : Finite (Dot C) := Finite.of_injective Dot.id dot_inj

noncomputable instance dotFull : CompleteLattice (Dot C) := by
  let _ := Fintype.ofFinite (Dot C)
  exact Fintype.toCompleteLattice (Dot C)

def act {n : ℕ} (D : Chart n) (g : Fin n → Fin n) (x : Dot D) : Dot D := ⟨g x.id⟩

def op {n : ℕ} (D : Chart n) (t : Bin (Fin n)) (x y : Dot D) : Dot D := ⟨t x.id y.id⟩

theorem coreCheck (D : Chart N) (g : Fin N → Fin N)
    (a : ∀ x, D.le (g x) x) (b : ∀ x, g (g x) = g x)
    (c : ∀ x y, g (D.j x y) = D.j (g x) (g y)) : coreMap (act D g) := by
  refine ⟨fun x => a x.id,fun x => dot_inj (b x.id),?_⟩
  intro S h
  exact finiteLeft (T:=fun (_ : Dot D) y => act D g y)
    (fun _ x y => dot_inj (c x.id y.id)) ⊥ S h

theorem weakCheck (D : Chart N) (g : Fin N → Fin N) (h : coreMap (act D g))
    (c : ∀ x y z, g (D.m x (D.j y z)) = D.j (g (D.m x y)) (g (D.m x z))) :
    weakF (act D g) :=
  h.weak (finiteLeft (fun x y z => dot_inj (c x.id y.id z.id)))

theorem normCheck (D : Chart N) (t : Bin (Fin N))
    (u : ∀ x, t D.peak x = x)
    (j : ∀ x y z, t x (D.j y z) = D.j (t x y) (t x z))
    (c : ∀ x y, t x y = t y x)
    (a : ∀ x y z, t (t x y) z = t x (t y z)) : leftT (op D t) := by
  have h : joins (op D t) := fun x y z => dot_inj (j x.id y.id z.id)
  refine ⟨⟨fun x => dot_inj (u x.id),?_,fun x y => dot_inj (c x.id y.id),
    fun x y z => dot_inj (a x.id y.id z.id)⟩,finiteLeft h⟩
  intro x y z l
  have e := h x y z
  rw [sup_eq_right.mpr l] at e
  exact le_sup_left.trans e.ge

def mThree : Chart 5 where
  base := 0
  peak := 4
  le x y := Nat.testBit (![31,18,20,24,16] x) y.val
  j := ![![0,1,2,3,4],
    ![1,1,4,4,4],
    ![2,4,2,4,4],
    ![3,4,4,3,4],
    ![4,4,4,4,4]]
  m := ![![0,0,0,0,0],
    ![0,1,0,0,1],
    ![0,0,2,0,2],
    ![0,0,0,3,3],
    ![0,1,2,3,4]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def heOne : Chart 7 where
  base := 0
  peak := 6
  le x y := Nat.testBit (![127,94,92,72,80,112,64] x) y.val
  j := ![![0,1,2,3,4,5,6],
    ![1,1,2,3,4,4,6],
    ![2,2,2,3,4,4,6],
    ![3,3,3,3,6,6,6],
    ![4,4,4,6,4,4,6],
    ![5,4,4,6,4,5,6],
    ![6,6,6,6,6,6,6]]
  m := ![![0,0,0,0,0,0,0],
    ![0,1,1,1,1,0,1],
    ![0,1,2,2,2,0,2],
    ![0,1,2,3,2,0,3],
    ![0,1,2,2,4,5,4],
    ![0,0,0,0,5,5,5],
    ![0,1,2,3,4,5,6]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def heTwo : Chart 6 where
  base := 0
  peak := 5
  le x y := Nat.testBit (![63,62,60,40,48,32] x) y.val
  j := ![![0,1,2,3,4,5],
    ![1,1,2,3,4,5],
    ![2,2,2,3,4,5],
    ![3,3,3,3,5,5],
    ![4,4,4,5,4,5],
    ![5,5,5,5,5,5]]
  m := ![![0,0,0,0,0,0],
    ![0,1,1,1,1,1],
    ![0,1,2,2,2,2],
    ![0,1,2,3,2,3],
    ![0,1,2,2,4,4],
    ![0,1,2,3,4,5]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def heThree : Chart 10 where
  base := 0
  peak := 9
  le x y := Nat.testBit (![1023,1022,1020,968,976,992,960,640,768,512] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9],
    ![1,1,2,3,4,5,6,7,8,9],
    ![2,2,2,3,4,5,6,7,8,9],
    ![3,3,3,3,6,6,6,7,8,9],
    ![4,4,4,6,4,6,6,7,8,9],
    ![5,5,5,6,6,5,6,7,8,9],
    ![6,6,6,6,6,6,6,7,8,9],
    ![7,7,7,7,7,7,7,7,9,9],
    ![8,8,8,8,8,8,8,9,8,9],
    ![9,9,9,9,9,9,9,9,9,9]]
  m := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1,1,1],
    ![0,1,2,2,2,2,2,2,2,2],
    ![0,1,2,3,2,2,3,3,3,3],
    ![0,1,2,2,4,2,4,4,4,4],
    ![0,1,2,2,2,5,5,5,5,5],
    ![0,1,2,3,4,5,6,6,6,6],
    ![0,1,2,3,4,5,6,7,6,7],
    ![0,1,2,3,4,5,6,6,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def claim_14 : Prop :=
  ¬∃ f : Dot mThree → Dot mThree, fullF f

theorem refuteStrong {T : Bin (Dot mThree)} (k : strong T) (l : leftC T) : False := by
  have s := k.1
  have z (x y : Dot mThree) (e : x ⊓ y = ⊥) : T x y = ⊥ :=
    le_bot_iff.mp ((s.2.2.2 x y).trans e.le)
  have a : T ⊤ ⟨1⟩ = ⊥ := by
    rw [s.2.1,show (⊤ : Dot mThree) = ⟨2⟩ ⊔ ⟨3⟩ from rfl,l.joins,z _ _ rfl,z _ _ rfl,sup_bot_eq]
  have b : T ⊤ ⟨2⟩ = ⊥ := by
    rw [s.2.1,show (⊤ : Dot mThree) = ⟨1⟩ ⊔ ⟨3⟩ from rfl,l.joins,z _ _ rfl,z _ _ rfl,sup_bot_eq]
  have m := l.joins ⊤ ⟨1⟩ ⟨2⟩
  rw [a,b,sup_bot_eq,show (⟨1⟩ : Dot mThree) ⊔ ⟨2⟩ = ⊤ from rfl,k.2] at m
  exact (by decide +kernel : (4 : Fin 5) ≠ 0) (congrArg Dot.id m)

theorem prove_claim_14 : claim_14 := by
  rintro ⟨f,h⟩
  exact refuteStrong (prove_claim_7 _ f h) (prove_claim_6 _ f h.1).2

def mapTwo := act heTwo ![0,0,0,3,4,5]
def weakTwo := act heTwo ![0,0,2,2,2,2]
def mapOne := act heOne ![0,0,0,3,5,5,6]

def claim_15 : Prop :=
  fullF mapTwo ∧ mapTwo ⟨3⟩ ⊓ mapTwo ⟨4⟩ = ⟨2⟩ ∧ (⟨2⟩ : Dot heTwo) ∉ range mapTwo

theorem prove_claim_15 : claim_15 := by
  have b : coreMap mapTwo :=
    coreCheck _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨weakCheck _ _ b (by decide +kernel),rfl⟩,rfl,?_⟩
  exact fun h => (by decide +kernel : (0 : Fin 6) ≠ 2) (congrArg Dot.id ((b.mem _).mp h))

def tableTwo := op heTwo ![![0,0,0,0,0,0],![0,0,0,0,0,0],
    ![0,0,2,2,2,2],![0,0,2,2,2,2],![0,0,2,2,2,2],![0,0,2,2,2,2]]

def claim_16 : Prop :=
  weakF weakTwo ∧ induced weakTwo = tableTwo ∧ leftSub tableTwo

theorem prove_claim_16 : claim_16 := by
  have b : coreMap weakTwo :=
    coreCheck _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h : weakF weakTwo := weakCheck _ _ b (by decide +kernel)
  have a : ∀ i j, (weakTwo ((⟨i⟩ : Dot heTwo) ⊓ ⟨j⟩)).id = (tableTwo ⟨i⟩ ⟨j⟩).id := by decide +kernel
  have e : induced weakTwo = tableTwo := funext fun x => funext fun y =>
    (b.prod x y).trans (dot_inj (a x.id y.id))
  exact ⟨h,e,e ▸ prove_claim_6 _ _ h⟩

theorem oneZero {T : Bin (Dot heOne)} (t : tnorm T) (x y : Dot heOne)
    (e : x ⊓ y = ⊥) : T x y = ⊥ :=
  le_bot_iff.mp (((toPseudo t).infBound _ _).trans e.le)

theorem noOne : ¬ ∃ T : Bin (Dot heOne), leftT T := by
  rintro ⟨T,t,l⟩
  have j := l.joins
  have k := (toPseudo t).infBound
  have a : T ⟨2⟩ ⟨3⟩ = ⟨2⟩ := by
    have e := j ⟨2⟩ ⟨3⟩ ⟨5⟩
    rw [oneZero t ⟨2⟩ ⟨5⟩ rfl,sup_bot_eq,
      show (⟨3⟩ : Dot heOne) ⊔ ⟨5⟩ = ⊤ from rfl,t.2.2.1,t.1] at e
    exact e.symm
  have b : (⟨2⟩ : Dot heOne) ≤ T ⟨3⟩ ⟨4⟩ := by
    exact a.ge.trans ((t.2.2.1 _ _).le.trans (t.2.1 ⟨3⟩ (show (⟨2⟩ : Dot heOne) ≤ ⟨4⟩ from rfl)))
  have e := j ⟨3⟩ ⟨5⟩ ⟨1⟩
  rw [oneZero t ⟨3⟩ ⟨5⟩ rfl,bot_sup_eq] at e
  have bad : (⟨2⟩ : Dot heOne) ≤ ⟨1⟩ := b.trans (e.le.trans ((k _ _).trans inf_le_right))
  exact (by decide +kernel : ¬heOne.le 2 1) bad

def claim_17 : Prop :=
  fullF mapOne ∧ ¬completeJ (⊤ : Dot heOne) ∧ ¬ ∃ T : Bin (Dot heOne), leftT T

theorem prove_claim_17 : claim_17 := by
  have b : coreMap mapOne :=
    coreCheck _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨weakCheck _ _ b (by decide +kernel),rfl⟩,?_,noOne⟩
  intro h
  rcases prove_claim_3 _ _ h ⟨3⟩ ⟨5⟩ rfl with e|e
  · exact (by decide +kernel : (3 : Fin 7) ≠ 6) (congrArg Dot.id e)
  · exact (by decide +kernel : (5 : Fin 7) ≠ 6) (congrArg Dot.id e)

def claim_18 : Prop :=
  ¬∀ (X : Type) [CompleteLattice X] (f : X → X), fullF f → leftT (unitize (induced f))

theorem prove_claim_18 : claim_18 := fun h => noOne ⟨_,h _ _ prove_claim_17.1⟩

abbrev ExtN := WithTop ℕ

def stair (x : ExtN) : ExtN := if x ≤ 1 then ⊥ else x

theorem stairCore : coreMap stair := by
  have m (x : ExtN) : stair x ≤ x := by unfold stair;split <;> simp
  refine ⟨m,?_,?_⟩
  · intro x
    by_cases a : x ≤ 1 <;> simp [stair,a]
  intro S _
  have b : sSup (stair '' S) ≤ sSup S := by
    refine sSup_le ?_
    rintro _ ⟨y,hy,rfl⟩
    exact (m _).trans (le_sSup hy)
  by_cases l : sSup S ≤ 1
  · rw [stair,ite_eq_left l]
    refine le_antisymm bot_le (sSup_le ?_)
    rintro _ ⟨y,hy,rfl⟩
    simp [stair,(le_sSup hy).trans l]
  rw [stair,ite_eq_right l]
  have d : sSup S ≤ 1 ⊔ sSup (stair '' S) := by
    refine sSup_le fun x hx => ?_
    by_cases h : x ≤ 1
    · exact h.trans le_sup_left
    · exact le_sup_of_le_right (le_sSup ⟨x,hx,ite_eq_right h⟩)
  exact le_antisymm ((le_sup_iff.mp d).resolve_left l) b

def bigN : Set ExtN := Ico (↑(2 : ℕ)) ⊤

theorem infinitySup : sSup bigN = ⊤ := by
  generalize e : sSup bigN = z
  induction z using WithTop.recTopCoe with
  | top => rfl
  | coe n =>
    have a : WithTop.some (n+2 : ℕ) ∈ bigN := ⟨WithTop.coe_le_coe.mpr (show 2 ≤ n + 2 by omega),WithTop.coe_lt_top _⟩
    have b : n+2 ≤ n := WithTop.coe_le_coe.mp ((le_sSup a).trans e.le)
    omega

def claim_19 : Prop :=
  fullF stair ∧ ¬completeJ (⊤ : ExtN) ∧ ¬leftT (unitize (induced stair))

theorem prove_claim_19 : claim_19 := by
  have h : fullF stair :=
    ⟨stairCore.byRange (fun x _ y _ => le_total x y),ite_eq_right WithTop.one_lt_top.not_ge⟩
  refine ⟨h,fun j => lt_irrefl _ (j bigN infinitySup).2,?_⟩
  intro t
  have n : bigN.Nonempty := ⟨_,le_rfl,WithTop.coe_lt_top _⟩
  have z := t.2 1 bigN n
  rw [infinitySup,show unitize (induced stair) 1 ⊤ = 1 by simp [unitize]] at z
  have q : (1 : ExtN) ≤ ⊥ := by
    refine z.le.trans (sSup_le ?_)
    rintro _ ⟨y,hy,rfl⟩
    rw [unitize,ite_eq_right WithTop.one_lt_top.ne,ite_eq_right hy.2.ne,stairCore.prod]
    simp [stair,inf_le_left]
  exact (by decide : ¬(1 : ℕ) ≤ 0) (WithTop.coe_le_coe.mp q)

def closedOp {K : Type} (S : Set K) (T : Bin K) :=
  ∀ x ∈ S, ∀ y ∈ S, T x y ∈ S

def onSub (S : Set L) (T : Bin L) :=
  closedOp S T ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, y ≤ z → T x y ≤ T x z) ∧
  (∀ x ∈ S, ∀ y ∈ S, T x y = T y x) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, T (T x y) z = T x (T y z)) ∧
  ∀ x ∈ S, ∀ y ∈ S, T x y ≤ x ⊓ y

def onTN (S : Set L) (b : L) (T : Bin L) :=
  onSub S T ∧ b ∈ S ∧ ∀ x ∈ S, T b x = x

def onLC (S : Set X) (T : Bin X) :=
  ∀ x ∈ S, ∀ V : Set X, V ⊆ S → V.Nonempty → T x (sSup V) = sSup (T x '' V)

def onLeftSub (S : Set X) (T : Bin X) := onSub S T ∧ onLC S T
def onLeftT (S : Set X) (b : X) (T : Bin X) := onTN S b T ∧ onLC S T
def onAnn (a b : L) (T : Bin L) :=
  closedOp (Icc a b) T ∧ ∀ y ∈ Icc a b, T a y = a

def onStrong (a b : X) (T : Bin X) := onLeftSub (Icc a b) T ∧ T b b = b

def localMeet (S : Set X) (f : X → X) (x y : X) :=
  sSup ((f '' S) ∩ Iic (x ⊓ y))

def weakOn (a b : X) (f : X → X) :=
  let S := Icc a b
  (∀ x ∈ S, f x ∈ S ∧ f x ≤ x ∧ f (f x) = f x) ∧
  (∀ V : Set X, V ⊆ S → V.Nonempty → f (sSup V) = sSup (f '' V)) ∧
  (∀ V : Set X, V ⊆ f '' S → V.Nonempty → sSup V ∈ f '' S) ∧
  ∀ x ∈ f '' S, ∀ V : Set X, V ⊆ f '' S → V.Nonempty →
    localMeet S f x (sSup V) = sSup (localMeet S f x '' V)

def fullOn (a b : X) (f : X → X) := weakOn a b f ∧ f b = b

def localInd (a b : X) (f : X → X) (x y : X) := localMeet (Icc a b) f (f x) (f y)

variable {a b : X} {T : Bin X}

theorem sup_mem_int {V : Set X} (m : V ⊆ Icc a b) (v : V.Nonempty) : sSup V ∈ Icc a b := by
  obtain ⟨x,h⟩ := v
  exact ⟨(m h).1.trans (le_sSup h),sSup_le (fun _ g => (m g).2)⟩

theorem finiteOn [Finite X] {S : Set X} (j : ∀ x ∈ S, ∀ y ∈ S, y ⊔ x ∈ S)
    (c : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, T x (y ⊔ z) = T x y ⊔ T x z) : onLC S T := by
  have p (V : Set X) (h : V ⊆ S) (n : V.Nonempty) :
      sSup V ∈ S ∧ ∀ x ∈ S, T x (sSup V) = sSup (T x '' V) := by
    have fin := toFinite V
    induction V,fin using Set.Finite.induction_on with
    | empty => simp at n
    | @insert y V _ _ ih =>
      obtain ⟨r,s⟩ := insert_subset_iff.mp h
      rcases V.eq_empty_or_nonempty with e|e
      · simpa [e]
      · obtain ⟨q,t⟩ := ih s e
        rw [sSup_insert]
        refine ⟨j _ q _ r,?_⟩
        intro x hx
        rw [c x hx y r _ q,t x hx,image_insert_eq,sSup_insert]
  exact fun x hx V s n => (p V s n).2 x hx

theorem intSup {x y : X} (h : x ∈ Icc a b) (g : y ∈ Icc a b) : y ⊔ x ∈ Icc a b :=
  ⟨h.1.trans le_sup_right,sup_le g.2 h.2⟩

theorem intInf {x y : X} (h : x ∈ Icc a b) (g : y ∈ Icc a b) : x ⊓ y ∈ Icc a b :=
  ⟨le_inf h.1 g.1,inf_le_left.trans h.2⟩

theorem meetOn (ab : a ≤ b) : onTN (Icc a b) b (fun x y => x ⊓ y) := by
  exact ⟨⟨fun _ i _ j => intInf i j,fun x _ _ _ _ _ e => inf_le_inf_left x e,
    fun x _ y _ => inf_comm x y,fun x _ y _ z _ => inf_assoc x y z,fun _ _ _ _ => le_rfl⟩,
    ⟨ab,le_rfl⟩,fun _ h => inf_eq_right.mpr h.2⟩

theorem lcMeetOn [Finite X] (ab : a ≤ b)
    (d : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) :
    onLeftT (Icc a b) b (fun x y => x ⊓ y) :=
  ⟨meetOn ab,finiteOn (fun _ i _ j => intSup i j) d⟩

theorem meetCheck (D : Chart N) (i j : Fin N)
    (h : D.le i j)
    (d : ∀ x, D.le i x → D.le x j → ∀ y, D.le i y → D.le y j →
      ∀ z, D.le i z → D.le z j → D.m x (D.j y z) = D.j (D.m x y) (D.m x z)) :
    onLeftT (Icc (⟨i⟩ : Dot D) ⟨j⟩) ⟨j⟩ (fun x y => x ⊓ y) :=
  lcMeetOn h (fun x hx y hy z hz => dot_inj (d x.id hx.1 hx.2 y.id hy.1 hy.2 z.id hz.1 hz.2))

def claim_20 : Prop :=
  onLeftT (Icc (⟨0⟩ : Dot heOne) ⟨1⟩) ⟨1⟩ (fun x y => x ⊓ y) ∧
  onLeftT (Icc (⟨1⟩ : Dot heOne) ⟨2⟩) ⟨2⟩ (fun x y => x ⊓ y) ∧
  onLeftT (Icc (⟨2⟩ : Dot heOne) ⟨6⟩) ⟨6⟩ (fun x y => x ⊓ y) ∧
  (¬ ∃ T : Bin (Dot heOne), leftT T) ∧
  (¬(⟨5⟩ : Dot heOne) ≤ ⟨1⟩ ∧ ¬(⟨1⟩ : Dot heOne) ≤ ⟨5⟩) ∧
  (¬(⟨5⟩ : Dot heOne) ≤ ⟨2⟩ ∧ ¬(⟨2⟩ : Dot heOne) ≤ ⟨5⟩)

theorem prove_claim_20 : claim_20 :=
  ⟨meetCheck _ _ _ rfl (by decide +kernel),meetCheck _ _ _ rfl (by decide +kernel),
    meetCheck _ _ _ rfl (by decide +kernel),noOne,⟨Bool.false_ne_true,Bool.false_ne_true⟩,
    ⟨Bool.false_ne_true,Bool.false_ne_true⟩⟩

theorem local_mono (h : weakOn a b f) {x y : X} (u : x ∈ Icc a b) (v : y ∈ Icc a b)
    (e : x ≤ y) : f x ≤ f y := by
  have p := h.2.1 {x,y} (insert_subset u (singleton_subset_iff.mpr v)) (by simp)
  rw [sSup_pair,sup_eq_right.mpr e] at p
  exact (le_sSup (s:=(f '' {x,y})) (mem_image_of_mem f (by simp : x ∈ ({x,y} : Set X)))).trans p.ge

theorem local_product (h : weakOn a b f) {x y : X} (u : x ∈ Icc a b) (v : y ∈ Icc a b) :
    localInd a b f x y = f (x ⊓ y) := by
  have q := intInf u v
  apply IsGreatest.csSup_eq
  refine ⟨⟨mem_image_of_mem _ q,le_inf (local_mono h q u inf_le_left)
    (local_mono h q v inf_le_right)⟩,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,l⟩
  exact (h.1 _ hz).2.2.ge.trans (local_mono h (h.1 _ hz).1 q
    (le_trans l (inf_le_inf (h.1 _ u).2.1 (h.1 _ v).2.1)))

theorem constSub (ab : a ≤ b) : onLeftSub (Icc a b) (fun _ _ => a) := by
  refine ⟨⟨fun _ _ _ _ => ⟨le_rfl,ab⟩,fun _ _ _ _ _ _ _ => le_rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,fun _ u _ v => le_inf u.1 v.1⟩,?_⟩
  intro x _ V _ n
  simp [n.image_const]

theorem constWeak (ab : a ≤ b) : weakOn a b (fun _ => a) := by
  have n : (Icc a b).Nonempty := nonempty_Icc.mpr ab
  refine ⟨fun _ e => ⟨⟨le_rfl,ab⟩,e.1,rfl⟩,fun S _ s => by simp [s.image_const],?_,?_⟩
  · intro S g s
    rw [n.image_const] at g ⊢
    have m := s.subset_singleton_iff.mp g
    simp [m]
  · intro x _ S g s
    rw [n.image_const] at g
    have m := s.subset_singleton_iff.mp g
    simp [m]

theorem finiteWeak [Finite X] (p : ∀ x ∈ Icc a b, f x ∈ Icc a b ∧ f x ≤ x ∧ f (f x) = f x)
    (q : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f (x ⊔ y) = f x ⊔ f y)
    (r : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, f (x ⊓ (y ⊔ z)) = f (x ⊓ y) ⊔ f (x ⊓ z)) :
    weakOn a b f := by
  let S := Icc a b
  have m : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → f x ≤ f y := by
    intro x i y j l
    have t := q _ i _ j
    rw [sup_eq_right.mpr l] at t
    exact le_sup_left.trans t.ge
  have sub : f '' S ⊆ S := by rintro _ ⟨x,h,rfl⟩;exact (p _ h).1
  have fx : ∀ x ∈ f '' S, f x = x := by rintro _ ⟨x,h,rfl⟩;exact (p _ h).2.2
  have e (x y : X) (i : x ∈ S) (j : y ∈ S) : localMeet S f x y = f (x ⊓ y) := by
    apply IsGreatest.csSup_eq
    have k := intInf i j
    exact ⟨⟨mem_image_of_mem _ k,(p _ k).2.1⟩,fun z hz =>
      (fx z hz.1).ge.trans (m z (sub hz.1) _ k hz.2)⟩
  have closed (V : Set X) (h : V ⊆ f '' S) (v : V.Nonempty) : sSup V ∈ f '' S := by
    have u := sup_mem_int (h.trans sub) v
    exact ⟨_,u,le_antisymm (p _ u).2.1 (sSup_le (fun x hx =>
      (fx _ (h hx)).ge.trans (m x (sub (h hx)) _ u (le_sSup hx))))⟩
  refine ⟨p,?_,closed,?_⟩
  · intro V h v
    obtain ⟨x,hx⟩ := v
    exact finiteOn (T:=fun _ y => f y) (fun _ i _ j => intSup i j)
      (fun _ _ => q) x (h hx) V h ⟨x,hx⟩
  · intro x hx V h v
    have t := finiteOn (T:=fun x y => f (x ⊓ y)) (fun _ i _ j => intSup i j)
      r x (sub hx) V (h.trans sub) v
    rw [e _ _ (sub hx) (sub (closed V h v))]
    apply t.trans
    exact congrArg sSup (Set.image_congr (fun y hy => (e _ y (sub hx) (sub (h hy))).symm))

theorem segmentWeak (D : Chart N) (i j : Fin N) (g : Fin N → Fin N)
    (a : ∀ x, D.le i x → D.le x j → (D.le i (g x) ∧ D.le (g x) j) ∧ D.le (g x) x ∧ g (g x) = g x)
    (b : ∀ x, D.le i x → D.le x j → ∀ y, D.le i y → D.le y j → g (D.j x y) = D.j (g x) (g y))
    (c : ∀ x, D.le i x → D.le x j → ∀ y, D.le i y → D.le y j → ∀ z, D.le i z → D.le z j →
       g (D.m x (D.j y z)) = D.j (g (D.m x y)) (g (D.m x z))) :
    weakOn (⟨i⟩ : Dot D) ⟨j⟩ (act D g) := by
  refine finiteWeak ?_ (fun x hx y hy => dot_inj (b x.id hx.1 hx.2 y.id hy.1 hy.2))
    (fun x hx y hy z hz => dot_inj (c x.id hx.1 hx.2 y.id hy.1 hy.2 z.id hz.1 hz.2))
  intro x h
  obtain ⟨l,r,t⟩ := a x.id h.1 h.2
  exact ⟨l,r,dot_inj t⟩

def op7 : Bin (Fin 10) := ![![0,0,0,0,0,0,0,0,0,0],
  ![0,0,1,1,1,1,1,1,1,1],
  ![0,1,1,2,2,2,2,2,2,2],
  ![0,1,2,2,2,2,2,3,3,3],
  ![0,1,2,2,2,2,2,4,4,4],
  ![0,1,2,2,2,2,2,5,5,5],
  ![0,1,2,2,2,2,2,6,6,6],
  ![0,1,2,3,4,5,6,7,6,7],
  ![0,1,2,3,4,5,6,6,8,8],
  ![0,1,2,3,4,5,6,7,8,9]]

def table7 := op heThree op7

def op9 : Bin (Fin 10) := ![![0,0,0,0,0,0,0,0,0,0],
  ![0,1,1,1,1,1,1,1,1,1],
  ![0,1,2,2,2,2,2,2,2,2],
  ![0,1,2,2,2,2,2,3,3,3],
  ![0,1,2,2,2,2,2,4,4,4],
  ![0,1,2,2,2,2,2,5,5,5],
  ![0,1,2,2,2,2,2,6,6,6],
  ![0,1,2,3,4,5,6,7,6,7],
  ![0,1,2,3,4,5,6,6,8,8],
  ![0,1,2,3,4,5,6,7,8,9]]

def table9 := op heThree op9

abbrev D3 := Dot heThree

def lowMap := act heThree ![0,0,1,0,0,0,0,0,0,0]
def midMap := act heThree ![0,1,2,2,2,2,2,0,0,0]

def claim_21 : Prop :=
  onLeftSub (Icc (⟨2⟩ : D3) ⟨6⟩) (fun _ _ => ⟨2⟩) ∧
  onLeftT (Icc (⟨6⟩ : D3) ⊤) ⊤ (fun x y => x ⊓ y)

theorem prove_claim_21 : claim_21 :=
  ⟨constSub rfl,meetCheck heThree 6 9 rfl (by decide +kernel)⟩

def claim_22 : Prop := leftT table7

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  have e := h.1.2.2.2 ⟨3⟩ ⟨3⟩ ⟨2⟩
  exact (by decide +kernel : (1 : Fin 10) ≠ 2) (congrArg Dot.id e)

def claim_23 : Prop :=
  onLeftT (Icc (⟨0⟩ : D3) ⟨1⟩) ⟨1⟩ (fun x y => x ⊓ y) ∧
  weakOn (⟨1⟩ : D3) ⟨6⟩ midMap ∧ onLeftT (Icc (⟨6⟩ : D3) ⊤) ⊤ (fun x y => x ⊓ y)

theorem prove_claim_23 : claim_23 :=
  ⟨meetCheck heThree 0 1 rfl (by decide +kernel),
    segmentWeak _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    prove_claim_21.2⟩

def claim_24 : Prop := leftT table9

theorem refute_claim_24 : ¬ claim_24 := by
  intro h
  have e := h.1.2.2.2 ⟨3⟩ ⟨7⟩ ⟨8⟩
  exact (by decide +kernel : (3 : Fin 10) ≠ 2) (congrArg Dot.id e)

def claim_25 : Prop :=
  table7 ⟨2⟩ ⟨2⟩ = (⟨1⟩ : D3) ∧ (⟨1⟩ : D3) ≠ ⟨2⟩ ∧
  ¬EqOn (fun v : D3 × D3 => table7 v.1 v.2) (fun _ => (⟨2⟩ : D3))
    ((Icc (⟨2⟩ : D3) ⟨6⟩) ×ˢ (Icc (⟨2⟩ : D3) ⟨6⟩))

theorem prove_claim_25 : claim_25 := by
  have e : (⟨1⟩ : D3) ≠ ⟨2⟩ := by decide +kernel
  exact ⟨rfl,e,fun h => e (h (x:=(⟨2⟩,⟨2⟩)) ⟨⟨le_rfl,rfl⟩,⟨le_rfl,rfl⟩⟩)⟩

def claim_26 : Prop := weakOn (⟨0⟩ : D3) ⟨2⟩ lowMap

theorem refute_claim_26 : ¬claim_26 := by
  intro h
  have e := (h.1 ⟨2⟩ ⟨rfl,le_rfl⟩).2.2
  exact (by decide +kernel : (0 : Fin 10) ≠ 1) (congrArg Dot.id e)

def chainCuts (n : ℕ) (c : ℕ → X) :=
  0 < n ∧ c 0 = ⊥ ∧ c n = ⊤ ∧ ∀ i j, i < j → j ≤ n → c i < c j

def linearParts (n : ℕ) (c : ℕ → X) :=
  (∀ x, ∃ i < n, x ∈ Icc (c i) (c (i+1))) ∧
  ∀ i j, i < j → j < n → ∀ x ∈ Icc (c i) (c (i+1)), ∀ y ∈ Icc (c j) (c (j+1)), x ≤ y

def cutAt (x : X) := ∀ y, x ≤ y ∨ y ≤ x

theorem cut_mono {n : ℕ} {c : ℕ → X} (h : chainCuts n c) {i j : ℕ} (ij : i ≤ j) (j' : j ≤ n) :
    c i ≤ c j := ij.eq_or_lt.elim (fun e => (congrArg c e).le) (fun e => (h.2.2.2 i j e j').le)

theorem cut_linear {n : ℕ} {c : ℕ → X} (h : chainCuts n c) (p : ∀ i ≤ n, cutAt (c i)) :
    linearParts n c := by
  refine ⟨fun x => ?_,fun i j t u _ a _ b => a.2.trans ((cut_mono h t u.le).trans b.1)⟩
  have d : ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ x ≤ c j := ⟨n,h.1,le_rfl,h.2.2.1.symm ▸ le_top⟩
  let j := Nat.find d
  obtain ⟨u,v,w⟩ := (Nat.find_spec d : 0 < j ∧ j ≤ n ∧ x ≤ c j)
  have e : j - 1 + 1 = j := by omega
  refine ⟨j - 1,by omega,?_,by rw [e];exact w⟩
  by_cases l : j - 1 = 0
  · rw [l,h.2.1];exact bot_le
  exact (p (j-1) (by omega) x).resolve_right
    (fun k => (show j - 1 < Nat.find d from Nat.sub_lt u (by decide)).not_ge
      (Nat.find_min' d ⟨by omega,by omega,k⟩))

def claim_27 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (n : ℕ) (c : ℕ → X), chainCuts n c →
    (linearParts n c ↔ ∀ i ≤ n, cutAt (c i))

theorem prove_claim_27 : claim_27 := by
  intro X _ n c h
  refine ⟨?_,cut_linear h⟩
  intro q i hi x
  obtain ⟨j,hj,u,v⟩ := q.1 x
  rcases le_or_gt i j with e|e
  · exact Or.inl ((cut_mono h e hj.le).trans u)
  · exact Or.inr (v.trans (cut_mono h e hi))

def inside (a b x y : L) := x ∈ Ioc a b ∧ y ∈ Ioc a b

def follows (n : ℕ) (c : ℕ → X) (R : ℕ → Bin X) (T : Bin X) :=
  ∀ x y, (∀ i < n, inside (c i) (c (i+1)) x y → T x y = R i x y) ∧
    ((∀ i < n, ¬inside (c i) (c (i+1)) x y) → T x y = x ⊓ y)

def goodParts (n : ℕ) (c : ℕ → X) (R : ℕ → Bin X) :=
  (∀ i, i+1 < n → onLeftSub (Icc (c i) (c (i+1))) (R i)) ∧
  onLeftT (Icc (c (n-1)) (c n)) (c n) (R (n-1))

def claim_28 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (n : ℕ) (c : ℕ → X), chainCuts n c → linearParts n c →
    ∀ (R : ℕ → Bin X), (∀ i < n, onAnn (c i) (c (i+1)) (R i)) →
      ∀ T : Bin X, follows n c R T → (leftT T ↔ goodParts n c R)

def fourCuts : ℕ → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 3

def fourOps : ℕ → Bin (Fin 4)
  | 0 => fun _ _ => 0
  | 1 => fun _ _ => 1
  | _ => fun x y => x ⊓ y

def fourTable : Bin (Fin 4) :=
  ![![0,0,0,0],![0,0,1,1],![0,1,1,2],![0,1,2,3]]

theorem fourChain : chainCuts 3 fourCuts := by
  refine ⟨by decide,rfl,rfl,?_⟩
  intro i j h g
  interval_cases j <;> interval_cases i <;> decide +kernel

theorem fourLinear : linearParts 3 fourCuts := cut_linear fourChain (fun _ _ _ => le_total _ _)

theorem ann_sub (h : onSub (Icc a b) T) (ab : a ≤ b) : onAnn a b T := by
  refine ⟨h.1,fun y e => ?_⟩
  have m : a ∈ Icc a b := ⟨le_rfl,ab⟩
  exact le_antisymm ((h.2.2.2.2 a m y e).trans inf_le_left) (h.1 _ m _ e).1

theorem fourGood : goodParts 3 fourCuts fourOps := by
  constructor
  · intro i h
    have l : i ≤ 1 := by omega
    interval_cases i <;> exact constSub (by decide +kernel)
  · exact lcMeetOn (by decide +kernel) (fun _ _ _ _ _ _ => inf_sup_left _ _ _)

theorem ann_good {n : ℕ} {c : ℕ → X} {R : ℕ → Bin X} (h : chainCuts n c) (v : goodParts n c R) :
    ∀ i < n, onAnn (c i) (c (i+1)) (R i) := by
  intro i hi
  apply ann_sub _ (cut_mono h (Nat.le_succ _) hi)
  rcases eq_or_lt_of_le (show i+1 ≤ n from hi) with z|z
  · subst n
    exact v.2.1.1
  · exact (v.1 i z).1

theorem fourRule : follows 3 fourCuts fourOps fourTable := by
  have j : ∀ x y : Fin 4, (inside 0 1 x y → fourTable x y = 0) ∧
      (inside 1 2 x y → fourTable x y = 1) ∧ (inside 2 3 x y → fourTable x y = x ⊓ y) ∧
      (¬inside 0 1 x y → ¬inside 1 2 x y → ¬inside 2 3 x y → fourTable x y = x ⊓ y) := by
    have e (x y : Fin 4) : (x ⊓ y) = if x ≤ y then x else y := by
      split
      · exact inf_eq_left.mpr (by assumption)
      · exact inf_eq_right.mpr (le_of_not_ge (by assumption))
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [inside,e,fourTable,Fin.lt_def,Fin.le_def,Fin.ext_iff]
  intro x y
  obtain ⟨a,b,c,d⟩ := j x y
  refine ⟨?_,fun h => d (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))⟩
  intro i hi
  interval_cases i
  · exact a
  · exact b
  · exact c

theorem badFour : ¬leftT fourTable := fun h =>
  (by decide +kernel : (0 : Fin 4) ≠ 1) (h.1.2.2.2 2 2 1)

theorem refute_claim_28 : ¬claim_28 := fun h =>
  badFour ((h _ _ _ fourChain fourLinear _ (ann_good fourChain fourGood) _ fourRule).mpr fourGood)

def fromMaps (n : ℕ) (c : ℕ → X) (f : ℕ → X → X) (U : Bin X) (i : ℕ) : Bin X :=
  if i+1 = n then U else localInd (c i) (c (i+1)) (f i)

def claim_29 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (n : ℕ) (c : ℕ → X), chainCuts n c → linearParts n c →
    ∀ (U : Bin X), onAnn (c (n-1)) (c n) U →
    ∀ f : ℕ → X → X, (∀ i, i+1 < n → weakOn (c i) (c (i+1)) (f i)) →
    ∀ T : Bin X, follows n c (fromMaps n c f U) T →
      (leftT T ↔ onLeftT (Icc (c (n-1)) (c n)) (c n) U)

theorem refute_claim_29 : ¬ claim_29 := by
  intro h
  have lo (i : ℕ) (hi : i+1 < 3) := cut_mono fourChain (Nat.le_succ i) (le_of_lt hi)
  let f := fun (i : ℕ) (_ : Fin 4) => fourCuts i
  have w : ∀ i, i+1 < 3 → weakOn (fourCuts i) (fourCuts (i+1)) (f i) := fun i t => constWeak (lo i t)
  refine badFour ((h _ _ _ fourChain fourLinear (fourOps 2) (ann_good fourChain fourGood 2 (by decide))
    f w fourTable ?_).mpr fourGood.2)
  intro x y
  refine ⟨?_,(fourRule x y).2⟩
  intro i hi q
  rw [(fourRule x y).1 _ hi q,fromMaps]
  split
  · next e => rw [show i = 2 by omega]
  · next e =>
    have g : i+1 < 3 := by omega
    rw [local_product (w i g) ⟨q.1.1.le,q.1.2⟩ ⟨q.2.1.le,q.2.2⟩]
    have j : i ≤ 1 := by omega
    interval_cases i <;> rfl

def boolCuts (i : ℕ) : Bool := decide (i ≠ 0)

theorem boolChain : chainCuts 1 boolCuts := by
  refine ⟨by decide,rfl,rfl,?_⟩
  intro i j l u
  rw [show i = 0 by omega,show j = 1 by omega]
  decide +kernel

theorem boolLeft : leftT (fun x y : Bool => x ⊓ y) :=
  ⟨meetTN _,finiteLeft (fun _ _ _ => inf_sup_left _ _ _)⟩

theorem boolAnn : onAnn false true (fun x _ => x) :=
  ⟨fun _ h _ _ => h,fun _ _ => rfl⟩

theorem boolFail : ¬onLeftSub (Icc false true) (fun x _ => x) :=
  fun s => (Ne.symm Bool.false_ne_true) (s.1.2.2.1 true ⟨bot_le,le_rfl⟩ false ⟨le_rfl,le_top⟩)

theorem boolRule : follows 1 boolCuts (fun _ x _ => x) (fun x y => x ⊓ y) := by
  intro x y
  refine ⟨?_,fun _ => rfl⟩
  intro i hi h
  rw [show i = 0 by omega] at h
  have e : y = true := by
    cases y
    · exact (h.2.1.ne rfl).elim
    · rfl
  rw [e]
  exact inf_top_eq _

def claim_30 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (n : ℕ) (c : ℕ → X), chainCuts n c → linearParts n c →
    ∀ (R : ℕ → Bin X), (∀ i < n, onAnn (c i) (c (i+1)) (R i)) →
    ∀ T : Bin X, follows n c R T → leftT T →
    ∀ i < n, ∀ x ∈ Icc (c i) (c (i+1)), ∀ y ∈ Icc (c i) (c (i+1)),
      R i x y = if inside (c i) (c (i+1)) x y then T x y else c i

theorem refute_claim_30 : ¬claim_30 := by
  intro h
  have m := h Bool 1 boolCuts boolChain (cut_linear boolChain (fun _ _ _ => le_total _ _))
    (fun _ x _ => x) (fun i hi => by rw [show i = 0 by omega];exact boolAnn)
    _ boolRule boolLeft 0 (by decide) true ⟨bot_le,le_rfl⟩ false ⟨le_rfl,le_top⟩
  rw [ite_eq_right (fun v => v.2.1.ne rfl)] at m
  exact (Ne.symm Bool.false_ne_true) m

structure Bands (X : Type) where
  n : ℕ
  a : ℕ → X
  b : ℕ → X
  R : ℕ → Bin X
  f : ℕ → X → X
  U : Bin X

variable {P : Bands X}

def Bands.lo (P : Bands X) (i : ℕ) := if i = 0 then ⊥ else P.b (i-1)

def Bands.semi (P : Bands X) (printed : Bool) :=
  (∀ i ≤ P.n, (Ioc (P.a i) (P.b i)).Nonempty) ∧
  (∀ i ≤ P.n, ∀ j ≤ P.n, (if printed then i ≤ j else i < j) → P.b i ≤ P.a j) ∧
  (∀ i ≤ P.n, ∀ j ≤ P.n, i ≠ j → Disjoint (Ioo (P.a i) (P.b i)) (Ioo (P.a j) (P.b j))) ∧
  (∀ i ≤ P.n, cutAt (P.a i) ∧ cutAt (P.b i))

def Bands.ready (P : Bands X) :=
  (∀ i ≤ P.n, onAnn (P.a i) (P.b i) (P.R i)) ∧
  (∀ i ≤ P.n, weakOn (P.lo i) (P.a i) (P.f i)) ∧ onAnn (P.b P.n) ⊤ P.U

def Bands.rules (P : Bands X) (T : Bin X) :=
  ∀ x y, (inside (P.b P.n) ⊤ x y → T x y = P.U x y) ∧
    (∀ i ≤ P.n, inside (P.a i) (P.b i) x y → T x y = P.R i x y) ∧
    (∀ i ≤ P.n, inside (P.lo i) (P.a i) x y → T x y = localInd (P.lo i) (P.a i) (P.f i) x y) ∧
    (¬inside (P.b P.n) ⊤ x y → (∀ i ≤ P.n, ¬inside (P.a i) (P.b i) x y) →
      (∀ i ≤ P.n, ¬inside (P.lo i) (P.a i) x y) → T x y = x ⊓ y)

def Bands.above (P : Bands X) (T : Bin X) :=
  P.b P.n < ⊤ → (leftT T ↔ (∀ i ≤ P.n, onLeftSub (Icc (P.a i) (P.b i)) (P.R i)) ∧
    onLeftT (Icc (P.b P.n) ⊤) ⊤ P.U)

def Bands.finalPart (P : Bands X) (T : Bin X) :=
  P.b P.n = ⊤ → (leftT T ↔ (∀ i < P.n, onLeftSub (Icc (P.a i) (P.b i)) (P.R i)) ∧
    onLeftT (Icc (P.a P.n) (P.b P.n)) (P.b P.n) (P.R P.n))

def Bands.agrees (P : Bands X) (T : Bin X) (i : ℕ) :=
  ∀ x ∈ Icc (P.a i) (P.b i), ∀ y ∈ Icc (P.a i) (P.b i), T x y = P.R i x y

def Bands.later (P : Bands X) (T : Bin X) :=
  leftT T → ∀ i ≤ P.n, 0 < i →
    (P.agrees T i ↔ (P.b (i-1) < P.a i → fullOn (P.b (i-1)) (P.a i) (P.f i)) ∧
      (P.b (i-1) = P.a i → onStrong (P.a (i-1)) (P.b (i-1)) (P.R (i-1))))

def Bands.initial (P : Bands X) (T : Bin X) :=
  leftT T → ⊥ < P.a 0 → (P.agrees T 0 ↔ fullOn ⊥ (P.a 0) (P.f 0))

theorem printed_empty (P : Bands X) : ¬P.semi true := by
  intro h
  obtain ⟨x,a,b⟩ := h.1 0 (Nat.zero_le _)
  exact a.not_ge (b.trans (h.2.1 0 (Nat.zero_le _) 0 (Nat.zero_le _) le_rfl))

def claim_31 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (P : Bands X), P.semi true → P.ready →
    ∀ T : Bin X, P.rules T → P.above T ∧ P.finalPart T ∧ P.later T ∧ P.initial T

theorem prove_claim_31 : claim_31 := fun _ _ P h => (printed_empty P h).elim

def claim_32 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (P : Bands X), P.semi false → P.ready →
    ∀ T : Bin X, P.rules T → P.above T

def claim_33 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (P : Bands X), P.semi false → P.ready →
    ∀ T : Bin X, P.rules T → P.finalPart T

def claim_34 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (P : Bands X), P.semi false → P.ready →
    ∀ T : Bin X, P.rules T → P.later T

def claim_35 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (P : Bands X), P.semi false → P.ready →
    ∀ T : Bin X, P.rules T → P.initial T

theorem mkSemi (h : ∀ i ≤ P.n, P.a i < P.b i)
    (l : ∀ i ≤ P.n, ∀ j ≤ P.n, i < j → P.b i ≤ P.a j)
    (u : ∀ i ≤ P.n, cutAt (P.a i) ∧ cutAt (P.b i)) : P.semi false := by
  refine ⟨fun i hi => ⟨_,h _ hi,le_rfl⟩,l,?_,u⟩
  intro i hi j hj d
  apply disjoint_left.mpr
  intro x p q
  rcases d.lt_or_gt with e|e
  · exact q.1.not_ge (p.2.le.trans (l i hi j hj e))
  · exact p.1.not_ge (q.2.le.trans (l j hj i hi e))

theorem inner_impossible {x y : X} : ¬inside a a x y :=
  fun h => h.1.1.not_ge h.1.2

theorem ann_meet (l : a ≤ b) : onAnn a b (fun x y => x ⊓ y) :=
  ann_sub (meetOn l).1 l

def shortBands (m : ℕ) : Bands (Fin 4) where
  n := m
  a := fourCuts
  b i := fourCuts (i+1)
  R := fourOps
  f i _ := fourCuts i
  U x y := x ⊓ y

theorem shortLo (m i : ℕ) : (shortBands m).lo i = fourCuts i := by
  cases i <;> rfl

theorem shortSemi {m : ℕ} (h : m ≤ 2) : (shortBands m).semi false := by
  refine mkSemi ?_ ?_ (fun _ _ => ⟨fun _ => le_total _ _,fun _ => le_total _ _⟩)
  · intro i hi
    change i ≤ m at hi
    exact fourChain.2.2.2 i (i+1) (by omega) (by omega)
  · intro i _ j hj l
    change j ≤ m at hj
    exact cut_mono fourChain l (by omega)

theorem shortReady {m : ℕ} (h : m ≤ 2) : (shortBands m).ready := by
  refine ⟨?_,?_,ann_meet le_top⟩
  · intro i hi
    change i ≤ m at hi
    exact ann_good fourChain fourGood i (by omega)
  · intro i _
    rw [shortLo]
    exact constWeak le_rfl

theorem shortRule {m : ℕ} (l : 1 ≤ m) (h : m ≤ 2) : (shortBands m).rules fourTable := by
  intro x y
  have g := fourRule x y
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
    · exact g.1 2 (by decide) t
    · exact (inner_impossible (a:=(⊤ : Fin 4)) t).elim
  · intro i hi
    change i ≤ m at hi
    exact g.1 i (by omega)
  · intro i _ t
    rw [shortLo] at t
    exact (inner_impossible t).elim
  · intro k q _
    apply g.2
    intro i hi
    by_cases u : i ≤ m
    · exact q i u
    · rw [show i = 2 by omega]
      have e : m = 1 := by omega
      subst m
      exact k

theorem refute_claim_32 : ¬claim_32 := by
  intro h
  have r := h _ (shortBands 1) (shortSemi (by decide)) (shortReady (by decide)) _
    (shortRule (by decide) (by decide)) (show (2 : Fin 4) < 3 by decide)
  refine badFour (r.mpr ⟨?_,fourGood.2⟩)
  intro i hi
  change i ≤ 1 at hi
  exact fourGood.1 i (by omega)

theorem refute_claim_33 : ¬claim_33 := by
  intro h
  have r := h _ (shortBands 2) (shortSemi (by decide)) (shortReady (by decide)) _
    (shortRule (by decide) (by decide)) rfl
  refine badFour (r.mpr ⟨?_,fourGood.2⟩)
  intro i hi
  change i < 2 at hi
  exact fourGood.1 i (by omega)

theorem idWeak {X : Type} [Finite X] [CompleteLinearOrder X] (a b : X) : weakOn a b id :=
  finiteWeak (fun _ h => ⟨h,le_rfl,rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => inf_sup_left _ _ _)

theorem meetSelector {X : Type} [Finite X] [CompleteLinearOrder X] {P : Bands X}
    (k : ∀ i, P.f i = id) (t : P.U = fun x y => x ⊓ y)
    (h : ∀ i ≤ P.n, ∀ x y, inside (P.a i) (P.b i) x y → x ⊓ y = P.R i x y) :
    P.rules (fun x y => x ⊓ y) := by
  intro x y
  refine ⟨fun _ => by rw [t],fun i hi => h i hi x y,?_,fun _ _ _ => rfl⟩
  intro i _ q
  rw [k,local_product (idWeak _ _) ⟨q.1.1.le,q.1.2⟩ ⟨q.2.1.le,q.2.2⟩]
  rfl

def triPair : Bands (Fin 3) where
  n := 1
  a i := if i = 0 then 0 else 1
  b i := if i = 0 then 1 else 2
  R i x y := if i = 0 then x ⊓ y else x
  f _ := id
  U x y := x ⊓ y

def triSingle : Bands (Fin 3) where
  n := 0
  a _ := 1
  b _ := 2
  R _ x _ := x
  f _ := id
  U x y := x ⊓ y

theorem pairSemi : triPair.semi false := by
  refine mkSemi ?_ ?_ (fun _ _ => ⟨fun _ => le_total _ _,fun _ => le_total _ _⟩)
  · intro i h
    change i ≤ 1 at h
    interval_cases i <;> decide +kernel
  · intro i _ j e l
    change j ≤ 1 at e
    rw [show i = 0 by omega,show j = 1 by omega]
    exact le_rfl

theorem projectionAnn (a b : X) : onAnn a b (fun x _ => x) :=
  ⟨fun _ i _ _ => i,fun _ _ => rfl⟩

theorem pairReady : triPair.ready := by
  refine ⟨?_,fun _ _ => idWeak _ _,ann_meet le_top⟩
  intro i h
  change i ≤ 1 at h
  interval_cases i
  · exact ann_meet (show (0 : Fin 3) ≤ 1 by decide)
  · exact projectionAnn _ _

theorem pairRule : triPair.rules (fun x y => x ⊓ y) := by
  apply meetSelector (fun _ => rfl) rfl
  intro i h x y q
  change i ≤ 1 at h
  interval_cases i
  · rfl
  · change inside (1 : Fin 3) 2 x y at q
    have u := q.2.1
    exact inf_eq_left.mpr (show x ≤ y by omega)

theorem threeT : leftT (fun x y : Fin 3 => x ⊓ y) :=
  ⟨meetTN _,finiteLeft (fun _ _ _ => inf_sup_left _ _ _)⟩

theorem firstStrong : onStrong (0 : Fin 3) 1 (fun x y => x ⊓ y) := by
  have m := lcMeetOn (show (0 : Fin 3) ≤ 1 by decide) (fun _ _ _ _ _ _ => inf_sup_left _ _ _)
  exact ⟨⟨m.1.1,m.2⟩,inf_idem _⟩

theorem refute_claim_34 : ¬claim_34 := by
  intro h
  have p := h _ _ pairSemi pairReady _ pairRule threeT 1 le_rfl (by decide)
  have e := p.mpr ⟨fun a => (a.ne rfl).elim,fun _ => firstStrong⟩
  have b := e 2 ⟨by decide,le_rfl⟩ 1 ⟨le_rfl,by decide⟩
  change (2 : Fin 3) ⊓ 1 = 2 at b
  rw [inf_eq_right.mpr (by decide)] at b
  exact (by decide : (1 : Fin 3) ≠ 2) b

theorem singleSemi : triSingle.semi false := by
  refine mkSemi (fun _ _ => (by decide : (1 : Fin 3) < 2)) ?_
    (fun _ _ => ⟨fun _ => le_total _ _,fun _ => le_total _ _⟩)
  intro i _ j hj l
  change j ≤ 0 at hj
  omega

theorem singleReady : triSingle.ready :=
  ⟨fun _ _ => projectionAnn _ _,fun _ _ => idWeak _ _,ann_meet le_top⟩

theorem singleRule : triSingle.rules (fun x y => x ⊓ y) := by
  apply meetSelector (fun _ => rfl) rfl
  intro i _ x y q
  have u : (1 : Fin 3) < y := q.2.1
  exact inf_eq_left.mpr (show x ≤ y by omega)

theorem refute_claim_35 : ¬claim_35 := by
  intro h
  have p := h _ _ singleSemi singleReady _ singleRule threeT (by decide)
  have e := p.mpr ⟨idWeak _ _,rfl⟩
  have b := e 2 ⟨by decide,le_rfl⟩ 1 ⟨le_rfl,by decide⟩
  change (2 : Fin 3) ⊓ 1 = 2 at b
  rw [inf_eq_right.mpr (by decide)] at b
  exact (by decide : (1 : Fin 3) ≠ 2) b

def exA : Bands D3 where
  n := 0
  a _ := ⟨2⟩
  b _ := ⟨6⟩
  R _ _ _ := ⟨2⟩
  f _ := lowMap
  U x y := x ⊓ y

def exB : Bands D3 where
  n := 1
  a i := if i = 0 then ⟨0⟩ else ⟨6⟩
  b i := if i = 0 then ⟨1⟩ else ⟨9⟩
  R _ x y := x ⊓ y
  f i := if i = 0 then fun _ => ⟨0⟩ else midMap
  U x y := x ⊓ y

theorem d3Cuts (i : Fin 10) (e : ∀ j, heThree.le i j ∨ heThree.le j i) :
    cutAt (⟨i⟩ : D3) := fun y => e y.id

theorem d3LT (i j : Fin 10) (h : heThree.le i j ∧ ¬heThree.le j i) :
    (⟨i⟩ : D3) < ⟨j⟩ := h

def claim_36 : Prop := exA.semi true ∧ exB.semi true
theorem refute_claim_36 : ¬claim_36 := fun k => printed_empty _ k.1

def claim_37 : Prop := exA.semi false ∧ exB.semi false

theorem prove_claim_37 : claim_37 := by
  constructor
  · refine mkSemi (fun _ _ => d3LT 2 6 (by decide +kernel)) ?_
      (fun _ _ => ⟨d3Cuts 2 (by decide +kernel),d3Cuts 6 (by decide +kernel)⟩)
    intro i _ j h t
    change j ≤ 0 at h
    omega
  · refine mkSemi ?_ ?_ ?_
    · intro i hi
      change i ≤ 1 at hi
      interval_cases i
      · exact d3LT 0 1 (by decide +kernel)
      · exact d3LT 6 9 (by decide +kernel)
    · intro i _ j h t
      change j ≤ 1 at h
      rw [show i = 0 by omega,show j = 1 by omega]
      exact (show heThree.le 1 6 from rfl)
    · intro i hi
      change i ≤ 1 at hi
      interval_cases i
      · exact ⟨d3Cuts 0 (by decide +kernel),d3Cuts 1 (by decide +kernel)⟩
      · exact ⟨d3Cuts 6 (by decide +kernel),d3Cuts 9 (by decide +kernel)⟩

theorem exReady : exB.ready := by
  refine ⟨?_,?_,ann_meet le_top⟩
  · intro i h
    change i ≤ 1 at h
    interval_cases i
    · exact ann_meet bot_le
    · exact ann_meet le_top
  · intro i h
    change i ≤ 1 at h
    interval_cases i
    · exact constWeak le_rfl
    · exact prove_claim_23.2.1

def claim_38 : Prop := exA.rules table7

theorem refute_claim_38 : ¬claim_38 := by
  intro p
  have v : inside (⟨0⟩ : D3) ⟨2⟩ ⟨1⟩ ⟨2⟩ :=
    ⟨⟨d3LT 0 1 (by decide +kernel),rfl⟩,d3LT 0 2 (by decide +kernel),le_rfl⟩
  have e := (p ⟨1⟩ ⟨2⟩).2.2.1 0 le_rfl v
  have r : (⟨1⟩ : D3) ≤ ⊥ := by
    apply e.le.trans
    exact sSup_le (fun _ m => le_trans m.2 inf_le_left)
  exact (d3LT 0 1 (by decide +kernel)).not_ge r

def digitPair (i j x y : Fin 10) :=
  ((heThree.le i x ∧ ¬heThree.le x i) ∧ heThree.le x j) ∧
  ((heThree.le i y ∧ ¬heThree.le y i) ∧ heThree.le y j)

def claim_39 : Prop := exB.rules table9

theorem prove_claim_39 : claim_39 := by
  have test : ∀ i j, (digitPair 0 1 i j → op9 i j = heThree.m i j) ∧
      (digitPair 6 9 i j → op9 i j = heThree.m i j) ∧
      (digitPair 1 6 i j → op9 i j = (midMap ⟨heThree.m i j⟩).id) ∧
      (¬digitPair 1 6 i j → op9 i j = heThree.m i j) := by
    unfold digitPair
    decide +kernel
  intro x y
  obtain ⟨a,b,c,e⟩ := test x.id y.id
  refine ⟨fun t => (inner_impossible (a:=(⊤:D3)) t).elim,?_,?_,?_⟩
  · intro i hi
    change i ≤ 1 at hi
    interval_cases i
    · exact fun q => dot_inj (a q)
    · exact fun q => dot_inj (b q)
  · intro i hi q
    change i ≤ 1 at hi
    interval_cases i
    · exact (inner_impossible (a:=(⊥ : D3)) q).elim
    · have k := local_product (exReady.2.1 1 le_rfl)
        (x:=x) (y:=y) ⟨q.1.1.le,q.1.2⟩ ⟨q.2.1.le,q.2.2⟩
      exact (dot_inj (c q)).trans k.symm
  · intro _ _ v
    exact dot_inj (e (v 1 le_rfl))

def Bands.linear (P : Bands X) :=
  (∀ x, ∃ i ≤ P.n, x ∈ Icc (P.a i) (P.b i)) ∧
  ∀ i ≤ P.n, ∀ j ≤ P.n, i < j → ∀ x ∈ Icc (P.a i) (P.b i), ∀ y ∈ Icc (P.a j) (P.b j), x ≤ y

def Bands.touching (P : Bands X) :=
  P.a 0 = ⊥ ∧ P.b P.n = ⊤ ∧ ∀ i < P.n, P.b i = P.a (i+1)

def claim_40 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (P : Bands X), (∀ i ≤ P.n, P.a i < P.b i) →
    P.touching → P.linear

def splitDiamond : Bands (Dot mThree) where
  n := 1
  a i := if i = 0 then ⟨0⟩ else ⟨1⟩
  b i := if i = 0 then ⟨1⟩ else ⟨4⟩
  R _ _ _ := ⟨0⟩
  f _ := id
  U _ _ := ⟨0⟩

theorem refute_claim_40 : ¬claim_40 := by
  intro h
  have p : ∀ i ≤ splitDiamond.n, splitDiamond.a i < splitDiamond.b i := by
    intro i hi
    change i ≤ 1 at hi
    interval_cases i <;> exact ⟨rfl,Bool.false_ne_true⟩
  have e : splitDiamond.touching := ⟨rfl,rfl,fun i l => by
    change i < 1 at l
    rw [show i = 0 by omega]
    rfl⟩
  obtain ⟨i,hi,t,u⟩ := (h _ _ p e).1 ⟨2⟩
  change i ≤ 1 at hi
  interval_cases i
  · exact Bool.false_ne_true u
  · exact Bool.false_ne_true t

def claim_41 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (P : Bands X), P.semi false → P.touching → P.linear

theorem prove_claim_41 : claim_41 := by
  intro X _ P h t
  refine ⟨fun x => ?_,fun i hi j hj k _ a _ b => a.2.trans ((h.2.1 i hi j hj k).trans b.1)⟩
  have r : ∃ i, i ≤ P.n ∧ x ≤ P.b i := ⟨P.n,le_rfl,le_top.trans t.2.1.ge⟩
  obtain ⟨hi,k⟩ := Nat.find_spec r
  refine ⟨Nat.find r,hi,?_,k⟩
  rcases Nat.eq_zero_or_pos (Nat.find r) with a|a
  · rw [a,t.1];exact bot_le
  have j := Nat.find_min r (show Nat.find r - 1 < Nat.find r by omega)
  have e := t.2.2 (Nat.find r - 1) (by omega)
  rw [Nat.sub_add_cancel a] at e
  rw [← e]
  exact ((h.2.2.2 _ (show Nat.find r - 1 ≤ P.n by omega)).2 x).resolve_right
    (fun g => j ⟨by omega,g⟩)

theorem subRestrict {S : Set X} (t : leftT T) (c : closedOp S T) : onLeftSub S T :=
  ⟨⟨c,fun x _ _ _ _ _ k => t.1.2.1 x k,fun x _ y _ => t.1.2.2.1 x y,
    fun x _ y _ z _ => t.1.2.2.2 x y z,fun x _ y _ => (toPseudo t.1).infBound x y⟩,
    fun x _ V _ h => t.2 x V h⟩

def claim_42 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (T : Bin X), leftT T →
    (∀ a b : X, a ≤ b → closedOp (Ioc a b) T → onLeftSub (Ioc a b) T) ∧
    (∀ a b : X, a < b → b = ⊤ → closedOp (Ioc a b) T → onLeftT (Ioc a b) b T) ∧
    (∀ b : X, b < ⊤ → closedOp (Ioc b ⊤) T → onLeftT (Ioc b ⊤) ⊤ T)

theorem prove_claim_42 : claim_42 := by
  intro X _ T h
  have l (x : X) (n : x < ⊤) (c : closedOp (Ioc x ⊤) T) : onLeftT (Ioc x ⊤) ⊤ T :=
    ⟨⟨(subRestrict h c).1,⟨n,le_rfl⟩,fun _ _ => h.1.1 _⟩,(subRestrict h c).2⟩
  exact ⟨fun _ _ _ => subRestrict h,fun a b i e => by subst b;exact l a i,l⟩

def twin (x y a b : L) := x ∈ Icc a b ∧ y ∈ Icc a b

def claim_43 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (P : Bands X), P.semi false →
    ∀ x y : X, ¬x ≤ y → ¬y ≤ x →
      (∃ i ≤ P.n, twin x y (P.a i) (P.b i)) ∨
      (∃ i < P.n, twin x y (P.b i) (P.a (i+1))) ∨
      twin x y ⊥ (P.a 0) ∨ twin x y (P.b P.n) ⊤

theorem prove_claim_43 : claim_43 := by
  intro X _ P h x y e g
  have move (a b : X) (l : cutAt a) (r : cutAt b) (u : a ≤ x) (v : x ≤ b) : twin x y a b :=
    ⟨⟨u,v⟩,(l y).resolve_right (fun k => g (k.trans u)),(r y).resolve_left (fun k => e (v.trans k))⟩
  have s := h.2.2.2
  by_cases a : ∃ i, i ≤ P.n ∧ x ≤ P.b i
  · obtain ⟨hi,j⟩ := Nat.find_spec a
    rcases (s _ hi).1 x with l|l
    · exact Or.inl ⟨_,hi,move _ _ (s _ hi).1 (s _ hi).2 l j⟩
    right
    by_cases k : Nat.find a = 0
    · rw [k] at l
      exact Or.inr (Or.inl (move _ _ (fun _ => Or.inl bot_le) (s 0 (Nat.zero_le _)).1 bot_le l))
    have d : Nat.find a - 1 < Nat.find a := by omega
    have u := (s _ (d.le.trans hi)).2
    have b := (u x).resolve_right (fun t => Nat.find_min a d ⟨d.le.trans hi,t⟩)
    left
    refine ⟨Nat.find a - 1,lt_of_lt_of_le d hi,?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact move _ _ u (s _ hi).1 b l
  · have v := (s P.n le_rfl).2
    have b := (v x).resolve_right (fun t => a ⟨_,le_rfl,t⟩)
    exact Or.inr (Or.inr (Or.inr (move _ _ v (fun _ => Or.inr le_top) b le_top)))

variable {n : ℕ} {c : ℕ → X} {R : ℕ → Bin X} {x y z : X} {i j : ℕ}

theorem good_sub (p : goodParts n c R) (k : i < n) : onLeftSub (Icc (c i) (c (i+1))) (R i) := by
  rcases eq_or_lt_of_le (show i+1 ≤ n from k) with e|e
  · subst n
    exact ⟨p.2.1.1,p.2.2⟩
  · exact p.1 i e

theorem orderedBlocks (p : chainCuts n c) (d : i < j) (k : j < n)
    (u : x ∈ Ioc (c i) (c (i+1))) (v : y ∈ Ioc (c j) (c (j+1))) :
    x ≤ c j ∧ x < y := by
  have g := u.2.trans (cut_mono p d k.le)
  exact ⟨g,g.trans_lt v.1⟩

theorem block_mem (p : chainCuts n c) (l : linearParts n c) (w : x ≠ ⊥) :
    ∃ i < n, x ∈ Ioc (c i) (c (i+1)) := by
  obtain ⟨j,g,u,v⟩ := l.1 x
  rcases u.eq_or_lt with e|e
  · cases j with
    | zero => exact (w (e.symm.trans p.2.1)).elim
    | succ i => exact ⟨i,by omega,(p.2.2.2 i (i+1) (by omega) g.le).trans_eq e,e.ge⟩
  · exact ⟨j,g,e,v⟩

theorem mixed_value (p : chainCuts n c) (d : follows n c R T) (k : i < n)
    (u : x ∈ Ioc (c i) (c (i+1))) (v : y ∉ Ioc (c i) (c (i+1))) : T x y = x ⊓ y := by
  apply (d _ _).2
  intro j hj e
  rcases lt_trichotomy i j with s|s|s
  · exact (orderedBlocks p s hj u e.1).2.false
  · exact v (s.symm ▸ e.2)
  · exact (orderedBlocks p s k e.1 u).2.false

theorem sum_bound (g : goodParts n c R) (d : follows n c R T) (x y : X) : T x y ≤ x ⊓ y := by
  by_cases r : ∃ i < n, inside (c i) (c (i+1)) x y
  · obtain ⟨i,k,u,v⟩ := r
    rw [(d _ _).1 i k ⟨u,v⟩]
    exact (good_sub g k).1.2.2.2.2 x ⟨u.1.le,u.2⟩ y ⟨v.1.le,v.2⟩
  push Not at r
  exact ((d x y).2 r).le

theorem sum_symm (g : goodParts n c R) (d : follows n c R T) (x y : X) : T x y = T y x := by
  by_cases r : ∃ i < n, inside (c i) (c (i+1)) x y
  · obtain ⟨i,k,u,v⟩ := r
    rw [(d _ _).1 i k ⟨u,v⟩,(d _ _).1 i k ⟨v,u⟩]
    exact (good_sub g k).1.2.2.1 x ⟨u.1.le,u.2⟩ y ⟨v.1.le,v.2⟩
  push Not at r
  rw [(d x y).2 r,(d y x).2 (fun i k q => r i k ⟨q.2,q.1⟩),inf_comm]

theorem sum_unit (p : chainCuts n c) (g : goodParts n c R) (d : follows n c R T)
    (x : X) : T ⊤ x = x := by
  have r : n-1 < n := Nat.sub_lt p.1 (by decide)
  have e : n-1+1 = n := Nat.sub_add_cancel p.1
  have u : (⊤ : X) ∈ Ioc (c (n-1)) (c (n-1+1)) := by
    rw [e]
    exact ⟨(p.2.2.2 _ _ r le_rfl).trans_eq p.2.2.1,p.2.2.1.ge⟩
  by_cases v : x ∈ Ioc (c (n-1)) (c (n-1+1))
  · rw [(d _ _).1 _ r ⟨u,v⟩,← p.2.2.1]
    exact g.2.1.2.2 x ⟨v.1.le,by rw [p.2.2.1];exact le_top⟩
  · rw [mixed_value p d r u v,top_inf_eq]

theorem sum_mono (p : chainCuts n c) (l : linearParts n c) (g : goodParts n c R)
    (d : follows n c R T) (x : X) : Monotone (T x) := by
  intro y z e
  by_cases r : ∃ i < n, inside (c i) (c (i+1)) x z
  · obtain ⟨i,k,u,v⟩ := r
    rw [(d _ _).1 _ k ⟨u,v⟩]
    have t := (good_sub g k).1
    have ux : x ∈ Icc (c i) (c (i+1)) := ⟨u.1.le,u.2⟩
    by_cases a : c i < y
    · rw [(d _ _).1 _ k ⟨u,⟨a,e.trans v.2⟩⟩]
      exact t.2.1 _ ux _ ⟨a.le,e.trans v.2⟩ _ ⟨v.1.le,v.2⟩ e
    · have r : y ≤ c i := by
        rcases (prove_claim_27 _ _ _ p).mp l _ k.le y with w|w
        · exact (w.eq_or_lt.resolve_right a).ge
        · exact w
      exact (sum_bound g d x y).trans (inf_le_right.trans (r.trans (t.1 _ ux _ ⟨v.1.le,v.2⟩).1))
  push Not at r
  rw [(d x z).2 r]
  exact (sum_bound g d _ _).trans (inf_le_inf_left _ e)

theorem sum_left (p : chainCuts n c) (l : linearParts n c) (g : goodParts n c R)
    (d : follows n c R T) : leftC T := by
  have s := (prove_claim_27 _ n c p).mp l
  intro x S h
  refine le_antisymm ?_ (sSup_le ?_)
  case refine_2 =>
    rintro _ ⟨y,hy,rfl⟩
    exact sum_mono p l g d x (le_sSup hy)
  by_cases e : x = ⊥
  · exact (sum_bound g d _ _).trans (inf_le_left.trans (e.le.trans bot_le))
  obtain ⟨i,k,u⟩ := block_mem p l e
  by_cases a : sSup S ≤ c i
  · apply (sum_bound g d _ _).trans
    apply inf_le_right.trans
    refine sSup_le fun y hy => ?_
    have b := (le_sSup hy).trans a
    have m := mixed_value p d k u (fun j => j.1.not_ge b : y ∉ Ioc (c i) (c (i+1)))
    rw [inf_eq_right.mpr (b.trans u.1.le)] at m
    exact le_sSup ⟨_,hy,m⟩
  by_cases b : sSup S ≤ c (i+1)
  · let V := S ∩ Ioc (c i) (c (i+1))
    have lt (y : X) (q : ¬y ≤ c i) : c i < y := lt_of_le_not_ge ((s i k.le y).resolve_right q) q
    have v : V.Nonempty := by
      by_contra t
      exact a (sSup_le (fun y hy => Classical.byContradiction (fun q => t ⟨y,hy,lt _ q,(le_sSup hy).trans b⟩)))
    have eq : sSup S = sSup V := by
      refine le_antisymm (sSup_le fun y hy => ?_) (sSup_le_sSup inter_subset_left)
      by_cases q : y ≤ c i
      · obtain ⟨z,hz⟩ := v
        exact (q.trans hz.2.1.le).trans (le_sSup hz)
      · exact le_sSup ⟨hy,lt _ q,(le_sSup hy).trans b⟩
    rw [(d x _).1 i k ⟨u,lt _ a,b⟩,eq,
      (good_sub g k).2 x ⟨u.1.le,u.2⟩ V (fun _ r => ⟨r.2.1.le,r.2.2⟩) v]
    apply sSup_le_sSup
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy.1,(d _ _).1 i k ⟨u,hy.2⟩⟩
  · have v : ∃ y ∈ S, ¬y ≤ c (i+1) := by
      by_contra! q
      exact b (sSup_le q)
    obtain ⟨y,hy,r⟩ := v
    have m := mixed_value p d k u (fun j => r j.2 : y ∉ Ioc (c i) (c (i+1)))
    rw [inf_eq_left.mpr (u.2.trans ((s (i+1) k y).resolve_right r))] at m
    exact (sum_bound g d _ _).trans (inf_le_left.trans (le_sSup ⟨_,hy,m⟩))

def claim_44 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (n : ℕ) (c : ℕ → X), chainCuts n c → linearParts n c →
    ∀ R : ℕ → Bin X, goodParts n c R → ∀ T : Bin X, follows n c R T →
      (∀ x, T ⊤ x = x) ∧ (∀ x y, T x y = T y x) ∧ (∀ x, Monotone (T x)) ∧ leftC T

theorem prove_claim_44 : claim_44 := fun _ _ _ _ p l _ g _ d =>
  ⟨sum_unit p g d,sum_symm g d,sum_mono p l g d,sum_left p l g d⟩

def claim_45 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (n : ℕ) (c : ℕ → X), chainCuts n c → linearParts n c →
    ∀ R : ℕ → Bin X, goodParts n c R → ∀ T : Bin X, follows n c R T →
    ∀ i < n, ∀ x y z, inside (c i) (c (i+1)) x y → z ≤ c i → T (T x y) z = z

theorem refute_claim_45 : ¬claim_45 := by
  intro h
  have p := h _ _ _ fourChain fourLinear _ fourGood _ fourRule 1 (by decide) 2 2 1
    ⟨⟨by decide,le_rfl⟩,by decide,le_rfl⟩ le_rfl
  exact (by decide : (0 : Fin 4) ≠ 1) p

theorem overCut (p : chainCuts n c) (d : follows n c R T) (k : i ≤ n) (u : x ≤ c i)
    (v : c i < y) : T x y = x := by
  have q : ∀ j < n, ¬inside (c j) (c (j+1)) x y := by
    intro j hj e
    rcases lt_or_ge j i with t|t
    · exact v.not_ge (e.2.2.trans (cut_mono p t k))
    · exact e.1.1.not_ge (u.trans (cut_mono p t hj.le))
  rw [(d _ _).2 q,inf_eq_left.mpr (u.trans v.le)]

def seamUnit (n : ℕ) (c : ℕ → X) (R : ℕ → Bin X) (T : Bin X) :=
  ∀ i < n, ∀ x y, inside (c i) (c (i+1)) x y → R i x y = c i → ∀ z ≤ c i, T (c i) z = z

theorem seam_necessary (p : chainCuts n c) (g : goodParts n c R)
    (d : follows n c R T) (t : tnorm T) : seamUnit n c R T := by
  intro i hi x y q e z l
  rw [← e,← (d x y).1 _ hi q,t.2.2.2,sum_symm g d y z,
      overCut p d hi.le l q.2.1,sum_symm g d x z,overCut p d hi.le l q.1.1]

theorem active_lower (p : chainCuts n c) (g : goodParts n c R)
    (d : follows n c R T) (k : i < n) (v : x ∈ Icc (c i) (c (i+1)))
    (q : y ∈ Ioc (c i) (c (i+1))) : T x y = R i x y := by
  rcases v.1.eq_or_lt with e|e
  · subst x
    rw [overCut p d k.le le_rfl q.1,(ann_good p g i k).2 y ⟨q.1.le,q.2⟩]
  · exact (d _ _).1 _ k ⟨⟨e,v.2⟩,q⟩

theorem lower_case (p : chainCuts n c) (g : goodParts n c R)
    (d : follows n c R T) (r : seamUnit n c R T) (k : i < n)
    (u : inside (c i) (c (i+1)) x y) (e : z ≤ c i) : T (T x y) z = z := by
  rw [(d _ _).1 _ k u]
  have l := ((good_sub g k).1.1 x ⟨u.1.1.le,u.1.2⟩ y ⟨u.2.1.le,u.2.2⟩).1
  rcases l.eq_or_lt with a|a
  · rw [← a]
    exact r i k x y u a.symm z e
  · rw [sum_symm g d]
    exact overCut p d k.le e a

theorem blockCycle (p : chainCuts n c) (l : linearParts n c) (g : goodParts n c R)
    (d : follows n c R T) (r : seamUnit n c R T) (k : i < n)
    (u : inside (c i) (c (i+1)) x y) (z : X) : T (T x y) z = T (T y z) x := by
  have s := (prove_claim_27 _ _ _ p).mp l
  by_cases a : z ≤ c i
  · rw [lower_case p g d r k u a,sum_symm g d y z,
      overCut p d k.le a u.2.1,overCut p d k.le a u.1.1]
  have m : c i < z := lt_of_le_not_ge ((s _ k.le z).resolve_right a) a
  by_cases b : z ≤ c (i+1)
  · have w := (good_sub g k).1
    have ax := u.1.1.le
    have ay := u.2.1.le
    have t : x ∈ Icc (c i) (c (i+1)) := ⟨ax,u.1.2⟩
    have v : y ∈ Icc (c i) (c (i+1)) := ⟨ay,u.2.2⟩
    have f' : z ∈ Icc (c i) (c (i+1)) := ⟨m.le,b⟩
    have q : z ∈ Ioc (c i) (c (i+1)) := ⟨m,b⟩
    rw [(d _ _).1 i k u,(d _ _).1 i k ⟨u.2,q⟩,
      active_lower p g d k (w.1 _ t _ v) q,active_lower p g d k (w.1 _ v _ f') u.1,
      w.2.2.2.1 x t y v z f',w.2.2.1 _ t _ (w.1 _ v _ f')]
  · have e : c (i+1) < z := lt_of_le_not_ge ((s _ k z).resolve_right b) b
    have v := (sum_bound g d x y).trans (inf_le_left.trans u.1.2)
    rw [overCut p d k v e,overCut p d k u.2.2 e,sum_symm g d y x]

def apart (n : ℕ) (c : ℕ → X) (x y : X) := ∀ i < n, ¬inside (c i) (c (i+1)) x y

theorem apart_cmp (p : chainCuts n c) (l : linearParts n c) (u : apart n c x y) :
    x ≤ y ∨ y ≤ x := by
  by_cases h : x = ⊥
  · exact Or.inl (h.le.trans bot_le)
  by_cases f' : y = ⊥
  · exact Or.inr (f'.le.trans bot_le)
  obtain ⟨i,k,a⟩ := block_mem p l h
  obtain ⟨j,t,b⟩ := block_mem p l f'
  rcases lt_trichotomy i j with m|m|m
  · exact Or.inl (orderedBlocks p m t a b).2.le
  · subst j
    exact (u i k ⟨a,b⟩).elim
  · exact Or.inr (orderedBlocks p m k b a).2.le

theorem cycle_last (p : chainCuts n c) (l : linearParts n c) (g : goodParts n c R)
    (d : follows n c R T) (r : seamUnit n c R T) (x y z : X) :
    T (T x y) z = T (T y z) x := by
  by_cases a : ∃ i < n, inside (c i) (c (i+1)) x y
  · obtain ⟨i,k,u⟩ := a
    exact blockCycle p l g d r k u z
  by_cases b : ∃ i < n, inside (c i) (c (i+1)) y z
  · obtain ⟨i,k,u⟩ := b
    rw [sum_symm g d x y,sum_symm g d y z]
    exact (blockCycle p l g d r k (x:=z) (y:=y) ⟨u.2,u.1⟩ x).symm
  by_cases e : ∃ i < n, inside (c i) (c (i+1)) z x
  · obtain ⟨i,k,u⟩ := e
    have j := blockCycle p l g d r k (x:=x) (y:=z) ⟨u.2,u.1⟩ y
    rw [sum_symm g d x z,sum_symm g d z y] at j
    exact (blockCycle p l g d r k u y).symm.trans j
  push Not at a b e
  have m : apart n c x z := fun i k h => e i k ⟨h.2,h.1⟩
  have v : apart n c y x := fun i k h => a i k ⟨h.2,h.1⟩
  have q : apart n c (x ⊓ y) z := by
    rcases apart_cmp p l a with j|j
    · rw [inf_eq_left.mpr j];exact m
    · rw [inf_eq_right.mpr j];exact b
  have w : apart n c (y ⊓ z) x := by
    rcases apart_cmp p l b with j|j
    · rw [inf_eq_left.mpr j];exact v
    · rw [inf_eq_right.mpr j];exact e
  rw [(d _ _).2 a,(d _ _).2 b,(d _ _).2 q,(d _ _).2 w,inf_assoc,inf_comm x]

theorem correctedSum (p : chainCuts n c) (l : linearParts n c) (g : goodParts n c R)
    (d : follows n c R T) : leftT T ↔ seamUnit n c R T := by
  refine ⟨fun t => seam_necessary p g d t.1,fun r => ⟨⟨sum_unit p g d,sum_mono p l g d,
    sum_symm g d,fun x y z => ?_⟩,sum_left p l g d⟩⟩
  exact (cycle_last p l g d r x y z).trans (sum_symm g d _ _)

structure Pieces (K I : Type) where
  a : I → K
  b : I → K
  r : I → Bin K

variable {I : Type} {F : Pieces L I} {V : Bin L} {S : Set L}

def Pieces.dataOK (F : Pieces L I) :=
  (∀ i, F.a i ≤ F.b i ∧ onTN (Icc (F.a i) (F.b i)) (F.b i) (F.r i)) ∧
  ∀ i j, i ≠ j → Disjoint (Ioo (F.a i) (F.b i)) (Ioo (F.a j) (F.b j))

def Pieces.takes (F : Pieces L I) (S : Set L) (V : Bin L) :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i, twin x y (F.a i) (F.b i) → V x y = F.r i x y) ∧
    ((∀ i, ¬twin x y (F.a i) (F.b i)) → V x y = x ⊓ y)

def Pieces.coherent (F : Pieces L I) :=
  ∀ x y : L, ∀ i j, twin x y (F.a i) (F.b i) → twin x y (F.a j) (F.b j) →
    F.r i x y = F.r j x y

noncomputable def Pieces.pick (F : Pieces L I) (x y : L) :=
  if p : ∃ i, twin x y (F.a i) (F.b i) then F.r p.choose x y else x ⊓ y

theorem pick_rules (k : F.coherent) (S : Set L) : F.takes S F.pick := by
  intro x _ y _
  unfold Pieces.pick
  split
  · next p =>
    exact ⟨fun i h => k x y p.choose i p.choose_spec h,fun v => (v p.choose p.choose_spec).elim⟩
  · next p => exact ⟨fun i h => (p ⟨i,h⟩).elim,fun _ => rfl⟩

theorem compatibleSum : F.coherent ↔ ∃! W : Bin L, F.takes univ W := by
  constructor
  · intro h
    refine ⟨F.pick,pick_rules h _,?_⟩
    intro W t
    funext x y
    unfold Pieces.pick
    split
    · next p => exact (t x trivial y trivial).1 _ p.choose_spec
    · next p => exact (t x trivial y trivial).2 (fun i q => p ⟨i,q⟩)
  · rintro ⟨W,h,_⟩ x y i j u v
    exact ((h x trivial y trivial).1 i u).symm.trans ((h x trivial y trivial).1 j v)

noncomputable def localD (a b x y : L) := if x = b then y else if y = b then x else a

theorem localDnorm {u v : L} (e : u ≤ v) : onTN (Icc u v) v (localD u v) := by
  have comm (x y : L) : localD u v x y = localD u v y x := by
    by_cases i : x = v <;> by_cases j : y = v <;> simp [localD,i,j]
  have bnd (x y : L) (i : x ∈ Icc u v) (j : y ∈ Icc u v) : localD u v x y ≤ x ⊓ y := by
    unfold localD
    split
    · next a => exact le_inf (j.2.trans a.ge) le_rfl
    split
    · next a => exact le_inf le_rfl (i.2.trans a.ge)
    · exact le_inf i.1 j.1
  refine ⟨⟨?_,?_,fun x _ y _ => comm x y,?_,fun x i y j => bnd x y i j⟩,⟨e,le_rfl⟩,
    fun x _ => by simp [localD]⟩
  · intro x i y j
    unfold localD
    split
    · exact j
    split
    · exact i
    · exact ⟨le_rfl,e⟩
  · intro x i y _ z k p
    by_cases a : x = v
    · simpa [localD,a] using p
    by_cases b : y = v
    · have c := le_antisymm k.2 (b.ge.trans p)
      simp [localD,a,b,c]
    · unfold localD
      simp only [a,b,↓reduceIte]
      split
      · exact i.1
      · exact le_rfl
  · intro x i y _ z _
    by_cases a : x = v
    · simp [localD,a]
    by_cases b : y = v
    · simp [localD,a,b]
    by_cases c : z = v
    · simp [localD,a,b,c];exact Eq.symm
    have d : u ≠ v := fun h => a (le_antisymm i.2 (h.ge.trans i.1))
    simp [localD,a,b,c,d]

noncomputable def overlapPair : Pieces (Dot heTwo) Bool where
  a i := if i then ⟨2⟩ else ⟨0⟩
  b i := if i then ⟨5⟩ else ⟨3⟩
  r i := if i then fun x y => x ⊓ y else localD ⟨0⟩ ⟨3⟩

def claim_46 : Prop :=
  ∀ (L I : Type) [Lattice L] [BoundedOrder L] [LinearOrder I] (F : Pieces L I),
    F.dataOK → ∃! W : Bin L, F.takes univ W

theorem refute_claim_46 : ¬claim_46 := by
  intro h
  have e : Disjoint (Ioo (⟨0⟩ : Dot heTwo) ⟨3⟩) (Ioo ⟨2⟩ ⟨5⟩) := by
    refine disjoint_left.mpr ?_
    rintro ⟨i⟩ x y
    have v : ∀ k, heTwo.le 0 k = true → heTwo.le k 3 = true → heTwo.le 2 k = true →
        heTwo.le k 2 = true ∨ heTwo.le 3 k = true := by decide +kernel
    rcases v i x.1.le x.2.le y.1.le with a|a
    · exact y.1.not_ge a
    · exact x.2.not_ge a
  have p : overlapPair.dataOK := by
    constructor
    · intro i
      cases i
      · exact ⟨by rfl,localDnorm (by rfl)⟩
      · exact ⟨by rfl,meetOn (by rfl)⟩
    · intro i j ne
      cases i <;> cases j
      · exact (ne rfl).elim
      · exact e
      · exact e.symm
      · exact (ne rfl).elim
  have k := compatibleSum.mpr (h _ _ overlapPair p)
  have r := k ⟨2⟩ ⟨2⟩ false true ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  change localD (⟨0⟩ : Dot heTwo) ⟨3⟩ ⟨2⟩ ⟨2⟩ = ⟨2⟩ at r
  rw [localD,ite_eq_right (by decide),ite_eq_right (by decide)] at r
  contradiction

def claim_47 : Prop :=
  ∀ (L I : Type) [Lattice L] [BoundedOrder L] [LinearOrder I] (F : Pieces L I),
    F.dataOK → (F.coherent ↔ ∃! W : Bin L, F.takes univ W)

theorem prove_claim_47 : claim_47 := fun _ _ _ _ _ _ _ => compatibleSum

def claim_48 : Prop :=
  ∃ (L I : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : LinearOrder I)
    (F : Pieces L I) (W : Bin L), F.dataOK ∧ F.takes univ W ∧ ¬tnorm W

theorem prove_claim_48 : claim_48 := by
  let F : Pieces (Dot heTwo) Unit := ⟨fun _ => ⟨0⟩,fun _ => ⟨3⟩,fun _ => localD ⟨0⟩ ⟨3⟩⟩
  have q : (⟨0⟩ : Dot heTwo) ≤ ⟨3⟩ := by exact rfl
  have c : F.coherent := fun _ _ _ _ _ _ => rfl
  have d := pick_rules c univ
  refine ⟨Dot heTwo,Unit,inferInstance,inferInstance,inferInstance,F,F.pick,
    ⟨fun _ => ⟨q,localDnorm q⟩,fun i j v => (v (Subsingleton.elim i j)).elim⟩,d,?_⟩
  intro t
  have e (x : Dot heTwo) : F.pick ⟨4⟩ x = ⟨4⟩ ⊓ x :=
    (d _ trivial _ trivial).2 (fun _ u => by
      have w : heTwo.le 4 3 = true := u.1.2
      contradiction)
  have j : F.pick ⟨2⟩ ⟨2⟩ = ⟨0⟩ := by
    have k := (d ⟨2⟩ trivial ⟨2⟩ trivial).1 () (by dsimp [twin,F,Set.mem_Icc];exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩)
    rw [k]
    change localD (⟨0⟩ : Dot heTwo) ⟨3⟩ ⟨2⟩ ⟨2⟩ = ⟨0⟩
    rw [localD,ite_eq_right (by decide),ite_eq_right (by decide)]
  have i : F.pick ⟨3⟩ ⟨2⟩ = ⟨2⟩ := by
    rw [(d ⟨3⟩ trivial ⟨2⟩ trivial).1 () (by dsimp [twin,F,Set.mem_Icc];exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩)]
    change localD (⟨0⟩ : Dot heTwo) ⟨3⟩ ⟨3⟩ ⟨2⟩ = ⟨2⟩
    rw [localD,ite_eq_left rfl]
  have a := t.2.2.2 ⟨4⟩ ⟨3⟩ ⟨2⟩
  rw [e,i,e] at a
  change F.pick ⟨2⟩ ⟨2⟩ = ⟨2⟩ at a
  rw [j] at a
  contradiction

abbrev seg := Icc (0 : ℝ) 1

def Pieces.segments (G : Pieces ℝ I) :=
  (∀ i, 0 ≤ G.a i ∧ G.a i < G.b i ∧ G.b i ≤ 1) ∧
  ∀ i j, i ≠ j → Disjoint (Ioo (G.a i) (G.b i)) (Ioo (G.a j) (G.b j))

noncomputable def lowerTo (a b t : ℝ) := (t-a)/(b-a)
noncomputable def raiseTo (a b t : ℝ) := a+(b-a)*t

noncomputable def transfer (f g : ℝ → ℝ) (W : Bin ℝ) : Bin ℝ :=
  fun x y => g (W (f x) (f y))

noncomputable def Pieces.scaled (G : Pieces ℝ I) : Pieces ℝ I :=
  ⟨G.a,G.b,fun i => transfer (lowerTo (G.a i) (G.b i)) (raiseTo (G.a i) (G.b i)) (G.r i)⟩

def claim_49 : Prop :=
  ∀ (I : Type) [LinearOrder I] (G : Pieces ℝ I), G.segments →
    (∀ i, onTN (Icc (G.a i) (G.b i)) (G.b i) (G.r i)) →
    ∃ W : Bin ℝ, G.scaled.takes seg W ∧ onTN seg 1 W

theorem refute_claim_49 : ¬claim_49 := by
  intro h
  let G : Pieces ℝ Unit := ⟨fun _ => 1/2,fun _ => 1,
    fun _ x y => max (1/2) x ⊓ max (1/2) y⟩
  have k : G.segments :=
    ⟨fun _ => by norm_num [G],fun i j v => (v (Subsingleton.elim i j)).elim⟩
  have m : ∀ i, onTN (Icc (G.a i) (G.b i)) (G.b i) (G.r i) := by
    intro i
    have r (x y : ℝ) (p : x ∈ Icc (G.a i) (G.b i)) (q : y ∈ Icc (G.a i) (G.b i)) :
        G.r i x y = x ⊓ y := by
      exact congrArg₂ (· ⊓ ·) (max_eq_right p.1) (max_eq_right q.1)
    have c : closedOp (Icc (G.a i) (G.b i)) (G.r i) := by
      intro x p y q
      rw [r x y p q]
      exact ⟨le_inf p.1 q.1,inf_le_left.trans p.2⟩
    have u : G.b i ∈ Icc (G.a i) (G.b i) := ⟨(k.1 i).2.1.le,le_rfl⟩
    refine ⟨⟨c,?_,?_,?_,fun x p y q => (r x y p q).le⟩,u,fun x p =>
      (r _ _ u p).trans (inf_eq_right.mpr p.2)⟩
    · intro x p y q z v e
      rw [r _ _ p q,r _ _ p v]
      exact inf_le_inf_left _ e
    · intro x p y q
      rw [r _ _ p q,r _ _ q p,inf_comm]
    · intro x p y q z v
      rw [r _ _ (c x p y q) v,r _ _ p (c y q z v),r _ _ p q,r _ _ q v,inf_assoc]
  obtain ⟨W,t,u⟩ := h Unit G k m
  have p : (1/2 : ℝ) ∈ seg := by norm_num [seg]
  have z := (t _ p _ p).1 () (by norm_num [twin,Pieces.scaled,G])
  have l := (u.1.2.2.2.2 _ p _ p).trans inf_le_left
  rw [z] at l
  norm_num [Pieces.scaled,G,transfer,lowerTo,raiseTo] at l

structure ChangeAxis (U V : Set ℝ) (u v : ℝ) (f g : ℝ → ℝ) : Prop where
  down : MapsTo f U V
  up : MapsTo g V U
  fg : Function.LeftInverse f g
  gf : Function.LeftInverse g f
  ft : f u = v
  gt : g v = u
  fm : StrictMono f
  gm : StrictMono g
  fc : Continuous f
  gc : Continuous g

variable {U D : Set ℝ} {u v : ℝ} {h k : ℝ → ℝ} {W : Bin ℝ} {G : Pieces ℝ I}

theorem ChangeAxis.reverse (p : ChangeAxis U D u v h k) : ChangeAxis D U v u k h :=
  ⟨p.up,p.down,p.gf,p.fg,p.gt,p.ft,p.gm,p.fm,p.gc,p.fc⟩

theorem ChangeAxis.norm (p : ChangeAxis U D u v h k) (t : onTN D v W) :
    onTN U u (transfer h k W) := by
  refine ⟨⟨fun _ a _ b => p.up (t.1.1 _ (p.down a) _ (p.down b)),
    fun _ a _ b _ c e => p.gm.monotone (t.1.2.1 _ (p.down a) _ (p.down b) _ (p.down c)
      (p.fm.monotone e)),fun _ a _ b => congrArg k (t.1.2.2.1 _ (p.down a) _ (p.down b)),
    ?_,?_⟩,p.gt ▸ p.up t.2.1,?_⟩
  · intro x a y b z c
    simp only [transfer,p.fg _,t.1.2.2.2.1 _ (p.down a) _ (p.down b) _ (p.down c)]
  · intro x a y b
    have r := t.1.2.2.2.2 _ (p.down a) _ (p.down b)
    exact le_inf ((p.gm.monotone (r.trans inf_le_left)).trans (p.gf x).le)
      ((p.gm.monotone (r.trans inf_le_right)).trans (p.gf y).le)
  · intro x a
    simp only [transfer,p.ft,t.2.2 _ (p.down a),p.gf _]

theorem affineAxis {a b : ℝ} (e : a < b) :
    ChangeAxis (Icc a b) seg b 1 (lowerTo a b) (raiseTo a b) := by
  have d := sub_pos.mpr e
  have fm : StrictMono (lowerTo a b) :=
    fun _ _ r => div_lt_div_of_pos_right (sub_lt_sub_right r _) d
  have gm : StrictMono (raiseTo a b) :=
    fun _ _ r => add_lt_add_right (mul_lt_mul_of_pos_left r d) _
  have f : lowerTo a b b = 1 := div_self d.ne'
  have g : raiseTo a b 1 = b := by simp [raiseTo]
  refine ⟨?_,?_,?_,?_,f,g,fm,gm,by unfold lowerTo;fun_prop,by unfold raiseTo;fun_prop⟩
  · intro x p
    exact ⟨div_nonneg (sub_nonneg.mpr p.1) d.le,(fm.monotone p.2).trans f.le⟩
  · intro x p
    exact ⟨le_add_of_nonneg_right (mul_nonneg d.le p.1),(gm.monotone p.2).trans g.le⟩
  · intro x
    simp [lowerTo,raiseTo,d.ne']
  · intro x
    unfold lowerTo raiseTo
    rw [mul_div_cancel₀ _ d.ne',add_sub_cancel]

theorem Pieces.segments.separate (e : G.segments) {i j : I} (n : i ≠ j) :
    G.b i ≤ G.a j ∨ G.b j ≤ G.a i := by
  by_contra! p
  obtain ⟨t,l,r⟩ := exists_between (show max (G.a i) (G.a j) < min (G.b i) (G.b j) from
    max_lt (lt_min (e.1 i).2.1 p.2) (lt_min p.1 (e.1 j).2.1))
  exact disjoint_left.mp (e.2 i j n)
    (show t ∈ Ioo (G.a i) (G.b i) from ⟨(max_lt_iff.mp l).1,(lt_min_iff.mp r).1⟩)
    ⟨(max_lt_iff.mp l).2,(lt_min_iff.mp r).2⟩

def Pieces.valid (G : Pieces ℝ I) :=
  G.segments ∧ ∀ i, onTN (Icc (G.a i) (G.b i)) (G.b i) (G.r i)

theorem Pieces.valid.subset (p : G.valid) (i : I) : Icc (G.a i) (G.b i) ⊆ seg :=
  Icc_subset_Icc (p.1.1 i).1 (p.1.1 i).2.2

theorem Pieces.valid.glueAt (p : G.valid) (i j : I) (x y : ℝ)
    (u : twin x y (G.a i) (G.b i)) (v : twin x y (G.a j) (G.b j)) (r : G.b i ≤ G.a j) :
    G.r i x y = G.r j x y := by
  have e := le_antisymm u.1.2 (r.trans v.1.1)
  have l := (p.2 j).1.1 x v.1 y v.2
  rw [show G.r i x y = y by rw [e];exact (p.2 i).2.2 y u.2]
  exact le_antisymm (u.2.2.trans (r.trans l.1))
    (((p.2 j).1.2.2.2.2 x v.1 y v.2).trans inf_le_right)

theorem Pieces.valid.consistent (p : G.valid) : G.coherent := by
  intro x y i j u v
  by_cases k : i = j
  · rw [k]
  rcases p.1.separate k with a|b
  · exact p.glueAt i j x y u v a
  · exact (p.glueAt j i x y v u b).symm

def Pieces.agrees (G : Pieces ℝ I) (W : Bin ℝ) := G.valid ∧ G.takes seg W

theorem Pieces.agrees.bound (p : G.agrees W) {x y : ℝ} (u : x ∈ seg) (v : y ∈ seg) :
    W x y ∈ seg ∧ W x y ≤ x ⊓ y := by
  by_cases q : ∃ i, twin x y (G.a i) (G.b i)
  · obtain ⟨i,t⟩ := q
    rw [(p.2 x u y v).1 i t]
    exact ⟨p.1.subset i ((p.1.2 i).1.1 x t.1 y t.2),(p.1.2 i).1.2.2.2.2 x t.1 y t.2⟩
  rw [(p.2 x u y v).2 (fun i h => q ⟨i,h⟩)]
  exact ⟨⟨le_inf u.1 v.1,inf_le_left.trans u.2⟩,le_rfl⟩

theorem Pieces.agrees.comm (p : G.agrees W) {x y : ℝ} (u : x ∈ seg) (v : y ∈ seg) :
    W x y = W y x := by
  by_cases q : ∃ i, twin x y (G.a i) (G.b i)
  · obtain ⟨i,t⟩ := q
    rw [(p.2 x u y v).1 i t,(p.2 y v x u).1 i ⟨t.2,t.1⟩]
    exact (p.1.2 i).1.2.2.1 x t.1 y t.2
  rw [(p.2 x u y v).2 (fun i h => q ⟨i,h⟩),
    (p.2 y v x u).2 (fun i h => q ⟨i,h.2,h.1⟩),inf_comm]

theorem Pieces.agrees.inner (p : G.agrees W) {x y : ℝ} (u : x ∈ seg) (v : y ∈ seg)
    (l : x ≤ y) (w : W x y ≠ x) : ∃ i, G.a i < x ∧ y < G.b i := by
  by_cases q : ∃ i, twin x y (G.a i) (G.b i)
  · obtain ⟨i,t⟩ := q
    have f := (p.2 x u y v).1 i t
    have k := (p.1.2 i).1.1 x t.1 y t.2
    refine ⟨i,lt_of_le_of_ne t.1.1 ?_,lt_of_le_of_ne t.2.2 ?_⟩
    · intro e
      apply w
      exact f.trans (le_antisymm (((p.1.2 i).1.2.2.2.2 x t.1 y t.2).trans inf_le_left)
        (e.ge.trans k.1))
    · intro e
      apply w
      rw [p.comm u v,(p.2 y v x u).1 i ⟨t.2,t.1⟩,e,(p.1.2 i).2.2 x t.1]
  exact (w (((p.2 x u y v).2 (fun i h => q ⟨i,h⟩)).trans (inf_eq_left.mpr l))).elim

theorem Pieces.agrees.across (p : G.agrees W) {x y : ℝ} (u : x ∈ seg) (v : y ∈ seg)
    (i : I) (l : x ≤ G.a i) (r : G.a i ≤ y) : W x y = x := by
  by_contra w
  obtain ⟨j,g,h⟩ := p.inner u v (l.trans r) w
  have m := g.trans_le l
  rcases p.1.1.separate (show j ≠ i by rintro rfl;exact lt_irrefl _ m) with a|a
  · exact h.not_ge (a.trans r)
  · exact (p.1.1.1 i).2.1.not_ge (a.trans m.le)

theorem Pieces.agrees.unit (p : G.agrees W) {x : ℝ} (u : x ∈ seg) : W 1 x = x := by
  have j : (1 : ℝ) ∈ seg := ⟨zero_le_one,le_rfl⟩
  rw [p.comm j u]
  by_contra w
  obtain ⟨i,_,r⟩ := p.inner u j u.2 w
  exact r.not_ge (p.1.1.1 i).2.2

theorem Pieces.agrees.incr (p : G.agrees W) {x y z : ℝ} (u : x ∈ seg) (v : y ∈ seg)
    (w : z ∈ seg) (l : y ≤ z) : W x y ≤ W x z := by
  by_cases q : ∃ i, twin x z (G.a i) (G.b i)
  · obtain ⟨i,t⟩ := q
    rw [(p.2 x u z w).1 i t]
    rcases le_total y (G.a i) with k|k
    · exact ((p.bound u v).2.trans inf_le_right).trans
        (k.trans ((p.1.2 i).1.1 x t.1 z t.2).1)
    have b : y ∈ Icc (G.a i) (G.b i) := ⟨k,l.trans t.2.2⟩
    rw [(p.2 x u y v).1 i ⟨t.1,b⟩]
    exact (p.1.2 i).1.2.1 x t.1 y b z t.2 l
  rw [(p.2 x u z w).2 (fun i h => q ⟨i,h⟩)]
  exact (p.bound u v).2.trans (inf_le_inf_left x l)

theorem Pieces.agrees.same (p : G.agrees W) (i : I) {x y z : ℝ}
    (u : x ∈ Icc (G.a i) (G.b i)) (v : y ∈ Icc (G.a i) (G.b i))
    (w : z ∈ Icc (G.a i) (G.b i)) : W (W x y) z = W (W y z) x := by
  have f := p.1.subset i
  have g := (p.1.2 i).1
  rw [(p.2 x (f u) y (f v)).1 i ⟨u,v⟩,(p.2 y (f v) z (f w)).1 i ⟨v,w⟩,
    (p.2 _ (f (g.1 x u y v)) z (f w)).1 i ⟨g.1 x u y v,w⟩,
    (p.2 _ (f (g.1 y v z w)) x (f u)).1 i ⟨g.1 y v z w,u⟩,g.2.2.2.1 x u y v z w,
    g.2.2.1 x u _ (g.1 y v z w)]

theorem Pieces.agrees.ordered (p : G.agrees W) {x y z : ℝ} (u : x ∈ seg) (v : y ∈ seg)
    (w : z ∈ seg) (l : x ≤ y) (r : y ≤ z) :
    W (W x y) z = W (W y z) x ∧ W (W x y) z = W (W x z) y := by
  by_cases q : ∃ i, twin x z (G.a i) (G.b i)
  · obtain ⟨i,t⟩ := q
    have m : y ∈ Icc (G.a i) (G.b i) := ⟨t.1.1.trans l,r.trans t.2.2⟩
    exact ⟨p.same i t.1 m t.2,by rw [p.comm u v];exact p.same i m t.1 t.2⟩
  have g (t : ℝ) (e : t ∈ seg) (h : t ≤ x) : W t z = t := by
    by_contra s
    obtain ⟨i,a,b⟩ := p.inner e w (h.trans (l.trans r)) s
    exact q ⟨i,⟨a.le.trans h,(l.trans r).trans b.le⟩,⟨a.le.trans (h.trans (l.trans r)),b.le⟩⟩
  have b := p.bound u v
  rw [g _ b.1 (b.2.trans inf_le_left),g x u le_rfl,p.comm (p.bound v w).1 u]
  refine ⟨?_,rfl⟩
  by_cases c : W y z = y
  · rw [c]
  obtain ⟨i,a,d⟩ := p.inner v w r c
  have h : x ≤ G.a i := le_of_not_ge (fun e =>
    q ⟨i,⟨e,(l.trans r).trans d.le⟩,⟨a.le.trans r,d.le⟩⟩)
  have j : twin y z (G.a i) (G.b i) := ⟨⟨a.le,r.trans d.le⟩,⟨a.le.trans r,d.le⟩⟩
  have o : G.a i ≤ W y z := by
    rw [(p.2 y v z w).1 i j]
    exact ((p.1.2 i).1.1 y j.1 z j.2).1
  rw [p.across u v i h a.le,p.across u (p.bound v w).1 i h o]

theorem Pieces.agrees.norm (p : G.agrees W) : onTN seg 1 W := by
  refine ⟨⟨fun _ a _ b => (p.bound a b).1,fun _ a _ b _ c e => p.incr a b c e,
    fun _ a _ b => p.comm a b,?_,fun _ a _ b => (p.bound a b).2⟩,
    ⟨zero_le_one,le_rfl⟩,fun _ a => p.unit a⟩
  intro x a y b z c
  rw [p.comm a (p.bound b c).1]
  rcases le_total x y with l|l
  · rcases le_total y z with r|r
    · exact (p.ordered a b c l r).1
    rw [p.comm b c]
    rcases le_total x z with e|e
    · have h := p.ordered a c b e r
      exact h.2.symm.trans h.1
    · have h := p.ordered c a b e l
      exact h.1.symm.trans h.2
  · rw [p.comm a b]
    rcases le_total x z with r|r
    · exact (p.ordered b a c l r).2
    rcases le_total y z with e|e
    · exact (p.ordered b c a e r).2.symm
    rw [p.comm b c]
    exact (p.ordered c b a e l).1.symm

def claim_50 : Prop :=
  ∀ (I : Type) [LinearOrder I] (G : Pieces ℝ I), G.segments →
    (∀ i, onTN seg 1 (G.r i)) →
    (∃ W : Bin ℝ, G.scaled.takes seg W) ∧
    ∀ W : Bin ℝ, G.scaled.takes seg W → onTN seg 1 W

theorem prove_claim_50 : claim_50 := by
  intro I _ G e h
  have q : G.scaled.valid := ⟨e,fun i => (affineAxis (e.1 i).2.1).norm (h i)⟩
  exact ⟨⟨_,pick_rules q.consistent _⟩,fun W r => Pieces.agrees.norm (G:=G.scaled) ⟨q,r⟩⟩

def claim_51 : Prop :=
  ∀ (I : Type) [LinearOrder I] (G : Pieces ℝ I), G.segments →
    (∀ i, onTN (Icc (G.a i) (G.b i)) (G.b i) (G.r i)) →
    (∃ W : Bin ℝ, G.takes seg W) ∧ ∀ W : Bin ℝ, G.takes seg W → onTN seg 1 W

theorem prove_claim_51 : claim_51 := by
  intro I _ G e t
  have q : G.valid := ⟨e,t⟩
  exact ⟨⟨_,pick_rules q.consistent _⟩,fun W r => Pieces.agrees.norm (G:=G) ⟨q,r⟩⟩

def opContinuous (U : Set ℝ) (W : Bin ℝ) :=
  ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (U ×ˢ U)

def archOp (a b : ℝ) (W : Bin ℝ) :=
  ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∃ n : ℕ, (W x)^[n] x < y

theorem ChangeAxis.cont (p : ChangeAxis U D u v h k) (t : opContinuous D W) :
    opContinuous U (transfer h k W) := by
  have a : Continuous (fun z : ℝ × ℝ => (h z.1,h z.2)) :=
    (p.fc.comp continuous_fst).prodMk (p.fc.comp continuous_snd)
  exact p.gc.comp_continuousOn (t.comp a.continuousOn
    (fun _ e => ⟨p.down e.1,p.down e.2⟩))

theorem ChangeAxis.arch {l r : ℝ} (p : ChangeAxis U D u v h k) (a : h l = r)
    (t : archOp r v W) : archOp l u (transfer h k W) := by
  intro x i y j
  have g (z : ℝ) (e : z ∈ Ioo l u) : h z ∈ Ioo r v :=
    ⟨a.ge.trans_lt (p.fm e.1),(p.fm e.2).trans_le p.ft.le⟩
  obtain ⟨n,b⟩ := t _ (g x i) _ (g y j)
  refine ⟨n,p.fm.lt_iff_lt.mp ?_⟩
  have d (m : ℕ) : h ((transfer h k W x)^[m] x) = (W (h x))^[m] (h x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change h (k (W (h x) _)) = _
      rw [p.fg _,ih]
  rw [d]
  exact b

def cNorm (W : Bin ℝ) := onTN seg 1 W ∧ opContinuous seg W
def ids (W : Bin ℝ) := {x | x ∈ seg ∧ W x x = x}

theorem cNorm.ct (p : cNorm W) {x : ℝ} (i : x ∈ seg) : ContinuousOn (W x) seg :=
  p.2.comp ((continuous_const.prodMk continuous_id).continuousOn)
    (fun _ e => ⟨i,e⟩)

theorem cNorm.compact (p : cNorm W) : IsCompact (ids W) := by
  have j : ContinuousOn (fun x => W x x) seg :=
    p.2.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ e => ⟨e,e⟩)
  exact (isCompact_Icc (a:=(0 : ℝ)) (b:=1)).of_isClosed_subset
    (isClosed_Icc.isClosed_eq j continuousOn_id) (fun _ e => e.1)

theorem cNorm.idmin (p : cNorm W) {z x : ℝ} (e : z ∈ ids W) (a : x ∈ seg) :
    W z x = z ⊓ x := by
  have f := p.1.1
  have u := e.1
  have b := f.2.2.2.2 z u x a
  rcases le_total z x with l|l
  · rw [inf_eq_left.mpr l]
    exact le_antisymm (b.trans inf_le_left) (e.2.ge.trans (f.2.1 _ u _ u _ a l))
  have j : (0 : ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  have g : W z 1 = z := (f.2.2.1 z u 1 p.1.2.1).trans (p.1.2.2 z u)
  obtain ⟨t,k,v⟩ := intermediate_value_Icc zero_le_one (p.ct u)
    (show x ∈ Icc (W z 0) (W z 1) from
      ⟨((f.2.2.2.2 z u 0 j).trans inf_le_right).trans a.1,l.trans g.ge⟩)
  rw [inf_eq_right.mpr l,← v,← f.2.2.2.1 _ u _ u _ k,e.2]

def gap (W : Bin ℝ) (a b : ℝ) :=
  a ∈ ids W ∧ b ∈ ids W ∧ a < b ∧ ∀ t ∈ Ioo a b, W t t ≠ t

variable {α β : ℝ}

theorem gap.subset (p : gap W α β) : Icc α β ⊆ seg :=
  Icc_subset_Icc p.1.1.1 p.2.1.1.2

theorem gap.norm (p : gap W α β) (q : cNorm W) : onTN (Icc α β) β W := by
  have g := q.1.1
  have e := p.subset
  refine ⟨⟨?_,fun _ a _ b _ c l => g.2.1 _ (e a) _ (e b) _ (e c) l,
    fun _ a _ b => g.2.2.1 _ (e a) _ (e b),
    fun _ a _ b _ c => g.2.2.2.1 _ (e a) _ (e b) _ (e c),
    fun _ a _ b => g.2.2.2.2 _ (e a) _ (e b)⟩,⟨p.2.2.1.le,le_rfl⟩,
    fun _ a => (q.idmin p.2.1 (e a)).trans (inf_eq_right.mpr a.2)⟩
  intro x a y b
  refine ⟨?_,((g.2.2.2.2 x (e a) y (e b)).trans inf_le_right).trans b.2⟩
  have d : W x α = α := by
    rw [g.2.2.1 x (e a) _ p.1.1,q.idmin p.1 (e a),inf_eq_left.mpr a.1]
  exact d.ge.trans (g.2.1 x (e a) α p.1.1 y (e b) b.1)

theorem gap.arch (p : gap W α β) (q : cNorm W) : archOp α β W := by
  intro x a y b
  let f : ℕ → ℝ := fun m => (W x)^[m] x
  have recu (n : ℕ) : f (n+1) = W x (f n) := Function.iterate_succ_apply' (W x) n x
  have t := q.1.1
  have k := p.subset (Ioo_subset_Icc_self a)
  have d (n : ℕ) : f n ∈ seg := by
    induction n with
    | zero => exact k
    | succ m ih => rw [recu];exact t.1 _ k _ ih
  have mono : Antitone f := antitone_nat_of_succ_le (by
    intro n
    rw [recu]
    exact (t.2.2.2.2 _ k _ (d n)).trans inf_le_right)
  by_contra! e
  have m : BddBelow (range f) := ⟨y,by rintro _ ⟨n,rfl⟩;exact e n⟩
  let z := ⨅ i, f i
  have zl : y ≤ z := le_ciInf e
  have zr : z ≤ x := ciInf_le m 0
  have s : z ∈ Ioo α β := ⟨b.1.trans_le zl,zr.trans_lt a.2⟩
  have i := p.subset (Ioo_subset_Icc_self s)
  have l := tendsto_atTop_ciInf mono m
  have u : Filter.Tendsto f Filter.atTop (nhdsWithin z seg) :=
    tendsto_nhdsWithin_iff.mpr ⟨l,Filter.Eventually.of_forall d⟩
  have fx : W x z = z := by
    have h := ((q.ct k) _ i).tendsto.comp u
    have j := l.comp (Filter.tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique h
    exact j.congr recu
  have const (n : ℕ) : W z (f n) = z := by
    have xz := (t.2.2.1 z i x k).trans fx
    induction n with
    | zero => exact xz
    | succ n ih => rw [recu,← t.2.2.2.1 _ i _ k _ (d n),xz,ih]
  apply p.2.2.2 z s
  apply tendsto_nhds_unique (((q.ct i) _ i).tendsto.comp u)
  exact (tendsto_const_nhds (x:=z)).congr (fun n => (const n).symm)

theorem gap.ends {a b x : ℝ} (p : gap W α β) (q : gap W a b)
    (m : x ∈ Ioo α β) (n : x ∈ Ioo a b) : a ≤ α ∧ β ≤ b := by
  constructor
  · by_contra! r
    exact p.2.2.2 a ⟨r,n.1.trans m.2⟩ q.1.2
  · by_contra! r
    exact p.2.2.2 b ⟨m.1.trans n.2,r⟩ q.2.1.2

abbrev Gaps (W : Bin ℝ) := {s : ℝ ×ₗ ℝ // gap W (ofLex s).1 (ofLex s).2}

noncomputable def factors (W : Bin ℝ) : Pieces ℝ (Gaps W) where
  a i := (ofLex i.val).1
  b i := (ofLex i.val).2
  r i := transfer (raiseTo (ofLex i.val).1 (ofLex i.val).2)
    (lowerTo (ofLex i.val).1 (ofLex i.val).2) W

theorem factors_ok (W : Bin ℝ) : (factors W).segments := by
  constructor
  · exact fun i => ⟨i.property.1.1.1,i.property.2.2.1,i.property.2.1.1.2⟩
  · intro i j ne
    refine disjoint_left.mpr ?_
    intro x m n
    have f := i.property.ends j.property m n
    have g := j.property.ends i.property n m
    exact ne (Subtype.ext (ofLex.injective
      (Prod.ext (le_antisymm g.1 f.1) (le_antisymm f.2 g.2))))

theorem cNorm.cover (p : cNorm W) {x y : ℝ} (i : x ∈ seg) (j : y ∈ seg)
    (l : x ≤ y) (s : W x y ≠ x) :
    ∃ r, twin x y ((factors W).a r) ((factors W).b r) := by
  have t := p.1.1
  have z : (0 : ℝ) ∈ ids W := by
    have h : (0 : ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
    exact ⟨h,le_antisymm ((t.2.2.2.2 0 h 0 h).trans inf_le_left) (t.1 0 h 0 h).1⟩
  have o : (1 : ℝ) ∈ ids W := ⟨p.1.2.1,p.1.2.2 1 p.1.2.1⟩
  have e (w : ℝ) (c : w ∈ ids W) (g : x ≤ w) (h : w ≤ y) : False := by
    have a := (p.idmin c i).trans (inf_eq_right.mpr g)
    apply s
    exact le_antisymm ((t.2.2.2.2 x i y j).trans inf_le_left)
      (((t.2.2.1 x i w c.1).trans a).ge.trans (t.2.1 x i w c.1 y j h))
  obtain ⟨a,r⟩ := (p.compact.inter_right (isClosed_Iic (a:=x))).exists_isGreatest
    ⟨0,z,i.1⟩
  obtain ⟨b,u⟩ := (p.compact.inter_right (isClosed_Ici (a:=x))).exists_isLeast
    ⟨1,o,i.2⟩
  have g : a ≤ x := r.1.2
  have h : y < b := lt_of_not_ge (e b u.1.1 u.1.2)
  have k : gap W a b := by
    refine ⟨r.1.1,u.1.1,g.trans_lt (l.trans_lt h),?_⟩
    intro w m eq
    have f : w ∈ ids W :=
      ⟨⟨r.1.1.1.1.trans m.1.le,m.2.le.trans u.1.1.1.2⟩,eq⟩
    rcases le_total w x with d|d
    · exact m.1.not_ge (r.2 ⟨f,d⟩)
    · exact m.2.not_ge (u.2 ⟨f,d⟩)
  exact ⟨⟨toLex (a,b),k⟩,⟨g,l.trans h.le⟩,⟨g.trans l,h.le⟩⟩

def claim_52 : Prop :=
  ∀ W : Bin ℝ, onTN seg 1 W → opContinuous seg W →
    ∃ (I : Type) (_ : LinearOrder I) (G : Pieces ℝ I), G.segments ∧
    (∀ i, onTN seg 1 (G.r i) ∧ opContinuous seg (G.r i) ∧ archOp 0 1 (G.r i)) ∧
    G.scaled.takes seg W

theorem prove_claim_52 : claim_52 := by
  intro W t c
  have p : cNorm W := ⟨t,c⟩
  refine ⟨Gaps W,inferInstance,factors W,factors_ok W,?_,?_⟩
  · intro i
    have k := (affineAxis i.property.2.2.1).reverse
    exact ⟨k.norm (i.property.norm p),k.cont (c.mono
      (prod_mono i.property.subset i.property.subset)),k.arch (by simp [raiseTo])
      (i.property.arch p)⟩
  · intro x m y n
    constructor
    · intro i _
      have e := affineAxis i.property.2.2.1
      simp only [Pieces.scaled,factors,transfer,e.gf _]
    · intro g
      rcases le_total x y with r|r
      · rw [inf_eq_left.mpr r]
        by_contra f
        obtain ⟨i,k⟩ := p.cover m n r f
        exact g i k
      · rw [inf_eq_right.mpr r,t.1.2.2.1 _ m _ n]
        by_contra f
        obtain ⟨i,k⟩ := p.cover n m r f
        exact g i ⟨k.2,k.1⟩

def claim_53 : Prop :=
  ∀ (W : Bin ℝ), onTN seg 1 W → IsCompact seg ∧ opContinuous seg W

theorem refute_claim_53 : ¬claim_53 := by
  intro h
  have n := localDnorm (show (0 : ℝ) ≤ 1 from zero_le_one)
  have j : cNorm (localD 0 1) := ⟨n,(h _ n).2⟩
  have z : (1/2 : ℝ) ∈ seg := by norm_num [seg]
  obtain ⟨x,_,e⟩ := intermediate_value_Icc zero_le_one (j.ct z)
    (show (1/4 : ℝ) ∈ Icc (localD 0 1 (1/2) 0) (localD 0 1 (1/2) 1) by
      norm_num [localD])
  by_cases k : x = 1 <;> norm_num [localD,k] at e

def claim_54 : Prop :=
  ∀ (X : Type) [CompleteLattice X] (n : ℕ) (c : ℕ → X), chainCuts n c → linearParts n c →
    ∀ (R : ℕ → Bin X), (∀ i < n, onAnn (c i) (c (i+1)) (R i)) →
    ∀ T : Bin X, follows n c R T → leftT T → goodParts n c R

theorem refute_claim_54 : ¬claim_54 := by
  intro h
  have m := h Bool 1 boolCuts boolChain (cut_linear boolChain (fun _ _ _ => le_total _ _))
    (fun _ x _ => x) (fun i hi => by rw [show i = 0 by omega];exact boolAnn)
    _ boolRule boolLeft
  exact boolFail ⟨m.2.1.1,m.2.2⟩

end Audit.A4765
