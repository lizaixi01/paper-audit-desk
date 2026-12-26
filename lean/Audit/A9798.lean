import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9798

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

def hasLC (X : Type) [CompleteLattice X] := ∃ T : Bin X, tnorm T ∧ leftC T

def hasP (X : Type) [CompleteLattice X] := ∃ T : Bin X, pseudo T ∧ leftC T
def hasJoinP (X : Type) [Lattice X] [BoundedOrder X] := ∃ T : Bin X, pseudo T ∧ joins T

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

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q
def M (q : L) := ∀ x y, x ⊓ y = q → x = q ∨ y = q
def completeJ (q : X) := ∀ S : Set X, sSup S = q → q ∈ S

def oneDist (L : Type) [Lattice L] [OrderTop L] :=
  ∀ a b : L, a ⊔ b = ⊤ → ∀ c : L, c = (c ⊓ a) ⊔ (c ⊓ b)
def distributive (L : Type) [Lattice L] :=
  ∀ x a b : L, x ⊓ (a ⊔ b) = (x ⊓ a) ⊔ (x ⊓ b)

theorem meetTN (L : Type) [Lattice L] [BoundedOrder L] :
    tnorm (fun a b : L => a ⊓ b) :=
  ⟨top_inf_eq,fun x _ _ e => inf_le_inf_left x e,inf_comm,inf_assoc⟩

theorem lcP (h : hasLC X) : hasP X := by
  obtain ⟨T,t,l⟩ := h
  exact ⟨T,toPseudo t,l⟩

def claim_1 : Prop := ∀ (X : Type) [CompleteLattice X] [Nontrivial X] (q : X), completeJ q → J q

theorem prove_claim_1 : claim_1 := by
  intro X _ _ q h x y e
  simpa [eq_comm (a:=q)] using h {x,y} (by simpa)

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

theorem chart_1dist (C : Chart N)
    (h : ∀ a b c : Fin N, C.j a b = C.peak → c = C.j (C.m c a) (C.m c b)) :
    oneDist (Dot C) :=
  fun _ _ e _ => dot_inj (h _ _ _ (congrArg Dot.id e))

def fig1star : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,330,484,328,504,480,320,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,6,3,3,6,6,8,8],
    ![2,6,2,6,5,5,6,7,8],
    ![3,3,6,3,3,6,6,8,8],
    ![4,3,5,3,4,5,6,7,8],
    ![5,6,5,6,5,5,6,7,8],
    ![6,6,6,6,6,6,6,8,8],
    ![7,8,7,8,7,7,8,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,0,0,1,0,1],
    ![0,0,2,0,0,2,2,2,2],
    ![0,1,0,3,4,4,3,4,3],
    ![0,0,0,4,4,4,4,4,4],
    ![0,0,2,4,4,5,5,5,5],
    ![0,1,2,3,4,5,6,5,6],
    ![0,0,2,4,4,5,5,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

-- Include the intervening statement that the converse fails in general.
-- The right-hand lattice in Figure 1 supplies a concrete nontrivial witness.
def claim_2 : Prop :=
  (∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L],
      (distributive L ∨ J (⊤ : L)) → oneDist L) ∧
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
      oneDist L ∧ ¬ distributive L

theorem prove_claim_2 : claim_2 := by
  constructor
  · intro L _ _ _ h a b e c
    rcases h with d|j
    · rw [← d,e,inf_top_eq]
    rcases j _ _ e with rfl|rfl <;> simp
  · have nt : Nontrivial (Dot fig1star) :=
      ⟨⟨⟨0⟩,⟨8⟩,fun e => (by decide : (0 : Fin 9) ≠ 8) (congrArg Dot.id e)⟩⟩
    refine ⟨Dot fig1star,inferInstance,inferInstance,nt,chart_1dist _ (by decide +kernel),?_⟩
    intro d
    have e := d ⟨3⟩ ⟨1⟩ ⟨2⟩
    exact (by decide : (3 : Fin 9) ≠ 1) (congrArg Dot.id e)

def claim_3 : Prop := ∀ (X : Type) [Order.Frame X] [Nontrivial X], hasLC X ∧ hasP X

theorem prove_claim_3 : claim_3 := by
  intro X _ _
  have h : hasLC X := by
    refine ⟨_,meetTN _,?_⟩
    intro a S _
    rw [sSup_image]
    exact inf_sSup_eq
  exact ⟨h,lcP h⟩

def claim_4 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L], hasJoinP L → oneDist L

theorem prove_claim_4 : claim_4 := by
  rintro L _ _ _ ⟨T,t,j⟩ a b e c
  apply le_antisymm _ (sup_le inf_le_left inf_le_left)
  have l := sup_le_sup (t.infBound c a) (t.infBound c b)
  rw [← j,e,t.2.2.2,t.1] at l
  exact l

end Audit.A9798
