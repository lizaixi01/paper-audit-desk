import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s22

open Set

open scoped Classical

abbrev Bin (X : Type) := X → X → X

variable {X : Type} {A B C : Set X} {P Q : Bin X}

structure Semi (A : Set X) (P : Bin X) : Prop where
  mul : ∀ x ∈ A, ∀ y ∈ A, P x y ∈ A
  comm : ∀ x ∈ A, ∀ y ∈ A, P x y = P y x
  assoc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, P (P x y) z = P x (P y z)

structure Regular [PartialOrder X] (A : Set X) (P : Bin X) : Prop extends Semi A P where
  inc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, y ≤ z → P x y ≤ P x z

structure Neutral [PartialOrder X] (A : Set X) (e : X) (P : Bin X) : Prop extends Regular A P where
  mem : e ∈ A
  unit : ∀ x ∈ A, P e x = x

def Uni [PartialOrder X] (e : X) (P : Bin X) := Neutral univ e P

variable {L : Type} [Lattice L] {e x y z : L} {T S R U : Bin L}

def middle [BoundedOrder L] (e : L) := ⊥ < e ∧ e < ⊤

abbrev Low (e : L) := Iic e
abbrev High (e : L) := Ici e

def sideways {Z : Type} [PartialOrder Z] (e x : Z) := ¬ x ≤ e ∧ ¬ e ≤ x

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

structure Dot (M : Chart N) where
  id : Fin N
  deriving DecidableEq

variable {M : Chart N}

theorem dot_inj : Function.Injective (Dot.id (M:=M)) := by rintro ⟨x⟩ ⟨y⟩ e;cases e;rfl

instance chartLat : Lattice (Dot M) where
  le x y := M.le x.id y.id
  le_refl x := (M.single _).1
  le_trans _ _ _ := M.trans _ _ _
  le_antisymm _ _ h g := dot_inj ((M.pairs _ _).1 h g)
  sup x y := ⟨M.j x.id y.id⟩
  le_sup_left _ _ := (M.pairs _ _).2.1
  le_sup_right _ _ := (M.pairs _ _).2.2.1
  sup_le _ _ _ := M.upper _ _ _
  inf x y := ⟨M.m x.id y.id⟩
  inf_le_left _ _ := (M.pairs _ _).2.2.2.1
  inf_le_right _ _ := (M.pairs _ _).2.2.2.2
  le_inf _ _ _ := M.lower _ _ _

instance chartBounds : BoundedOrder (Dot M) where
  top := ⟨M.peak⟩
  bot := ⟨M.base⟩
  le_top _ := (M.single _).2.2
  bot_le _ := (M.single _).2.1


def op (M : Chart N) (p : Bin (Fin N)) (x y : Dot M) : Dot M := ⟨p x.id y.id⟩


def filled (r : Dot M) (b : Fin N → Bool) :=
  ∀ x : Dot M, b x.id = true ↔ x ≤ r

def fig12 : Chart 11 where
  base := 0
  peak := 10
  le x y := Nat.testBit (![2047,1918,1644,1576,1584,1568,1600,1152,1280,1536,1024] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10],
    ![1,1,2,3,4,5,6,10,8,9,10],
    ![2,2,2,3,5,5,6,10,10,9,10],
    ![3,3,3,3,5,5,9,10,10,9,10],
    ![4,4,5,5,4,5,9,10,10,9,10],
    ![5,5,5,5,5,5,9,10,10,9,10],
    ![6,6,6,9,9,9,6,10,10,9,10],
    ![7,10,10,10,10,10,10,7,10,10,10],
    ![8,8,10,10,10,10,10,10,8,10,10],
    ![9,9,9,9,9,9,9,10,10,9,10],
    ![10,10,10,10,10,10,10,10,10,10,10]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,0,1,1,1],
    ![0,1,2,2,1,2,2,0,1,2,2],
    ![0,1,2,3,1,3,2,0,1,3,3],
    ![0,1,1,1,4,4,1,0,1,4,4],
    ![0,1,2,3,4,5,2,0,1,5,5],
    ![0,1,2,2,1,2,6,0,1,6,6],
    ![0,0,0,0,0,0,0,7,0,0,7],
    ![0,1,1,1,1,1,1,0,8,1,8],
    ![0,1,2,3,4,5,6,0,1,9,9],
    ![0,1,2,3,4,5,6,7,8,9,10]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D12 := Dot fig12
def e12 : D12 := ⟨2⟩
def r12 : D12 := ⟨5⟩
def q12 : D12 := ⟨4⟩
def labels12 : Fin 11 → Bool := fun i => i.val < 6
def small12 : Bin (Fin 11) := ![![0,0,0,3,4,5,0,0,0,0,0],
    ![0,1,1,3,4,5,0,0,0,0,0],
    ![0,1,2,3,4,5,0,0,0,0,0],
    ![3,3,3,3,4,5,0,0,0,0,0],
    ![4,4,4,4,4,5,0,0,0,0,0],
    ![5,5,5,5,5,5,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]
def big12 : Bin (Fin 11) := ![![0,0,0,3,4,5,6,7,8,9,10],
    ![0,1,1,3,4,5,6,7,8,9,10],
    ![0,4,2,3,4,5,6,7,8,9,10],
    ![3,3,3,3,4,5,10,10,10,10,10],
    ![4,4,4,4,4,5,10,10,10,10,10],
    ![5,5,5,5,5,5,10,10,10,10,10],
    ![6,6,6,10,10,10,10,10,10,10,10],
    ![7,7,7,10,10,10,10,10,10,10,10],
    ![8,8,8,10,10,10,10,10,10,10,10],
    ![9,9,9,10,10,10,10,10,10,10,10],
    ![10,10,10,10,10,10,10,10,10,10,10]]
def base12 := op fig12 small12
def full12 := op fig12 big12

variable [BoundedOrder L] {r q u v : L}

def fits (x y : L) : Prop := x ≤ y ∨ y ≤ x

def oblique (e r x : L) : Prop := sideways e x ∧ fits x r

def remote (e r x : L) : Prop := sideways r x ∧ fits x e

def farPair (e r x : L) : Prop := sideways e x ∧ sideways r x

def border (e r : L) (U : Bin L) :=
  ∀ x y, x ≤ r → y ≤ r → U x y ≤ e → x ≤ e ∧ y ≤ e

def Ub (e r : L) (U : Bin L) := Neutral (Low r) e U ∧ border e r U

def sep (e r q : L) :=
  ∀ i k, farPair e r i → fits i q → oblique e r k → sideways k i

def extra (e r : L) :=
  ∃ x, remote e r x ∨ farPair e r x ∨ (r < x ∧ x < ⊤)

def pairTop (e r : L) :=
  ∀ i k, farPair e r i → farPair e r k → i ≠ k → i ⊔ k = ⊤

def jump (e r q : L) :=
  ∀ i, farPair e r i → sideways q i → i ⊔ q = ⊤

def firstRegion (e r q : L) := (⊥ < q ∧ q < e) ∨ oblique e r q

noncomputable def outside (e r q : L) (x y : L) : L :=
  if farPair e r x ∧ farPair e r y then x ⊔ y ⊔ q else ⊤

noncomputable def crossUnit (e x y : L) : L := if x ≤ e then y else ⊤

noncomputable def expand (e r : L) (U F : Bin L) (x y : L) : L :=
  if x ≤ r then if y ≤ r then U x y else crossUnit e x y
  else if y ≤ r then crossUnit e y x else F x y

noncomputable def formula (e r q : L) (U : Bin L) : Bin L :=
  expand e r U (outside e r q)

def claim_1 : Prop := Uni e12 full12 ∧ full12 = formula e12 r12 q12 base12

end Audit.A4985s22
