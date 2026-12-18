import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s20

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

noncomputable def formulaDual (e r q : L) (U : Bin L) : Bin L :=
  formula (L:=Lᵒᵈ) e r q U

noncomputable def rowOf (e r x : L) : Fin 6 :=
  if x ≤ e then 0 else if x ≤ r then (if e ≤ x then 1 else 3)
  else if r ≤ x then 2 else if e ≤ x then 4 else 5

def innerIndex (i : Fin 6) := i = 0 ∨ i = 1 ∨ i = 3

noncomputable def diagram (e r q : L) (U : Bin L) (x y : L) :=
  let i := rowOf e r x
  let k := rowOf e r y
  if innerIndex i ∧ innerIndex k then U x y
  else if i = 0 then y else if k = 0 then x
  else if i = 5 ∧ k = 5 then x ⊔ y ⊔ q else ⊤

def upperInk (i : Fin 6) := i = 0 ∨ i = 1 ∨ i = 4

noncomputable def upperDiagram (e r q : L) (U : Bin L) (x y : L) :=
  let i := rowOf (L:=Lᵒᵈ) e r x
  let k := rowOf (L:=Lᵒᵈ) e r y
  if upperInk i ∧ upperInk k then U x y
  else if i = 0 then y else if k = 0 then x
  else if i = 5 ∧ k = 5 then x ⊓ y ⊓ q else ⊥



def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), middle r →
    ∀ U : Bin L, Neutral (High r) e U →
      ∀ x y : L, formulaDual e r q U x y = upperDiagram e r q U x y

end Audit.A4985s20
