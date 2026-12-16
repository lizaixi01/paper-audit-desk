import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s7

inductive QuiverConnected {V A : Type} (src tgt : A → V) : V → V → Prop where
  | refl (v : V) : QuiverConnected src tgt v v
  | fwd {u v : V} (a : A) : src a = u → tgt a = v → QuiverConnected src tgt u v
  | bwd {u v : V} (a : A) : src a = v → tgt a = u → QuiverConnected src tgt u v
  | trans {u v w : V} :
      QuiverConnected src tgt u v → QuiverConnected src tgt v w → QuiverConnected src tgt u w

def zEdge {V A : Type} (src tgt : A → V) (C : Set A) (e : A × Int) (x y : V × Int) : Prop :=
  x = (src e.1, e.2) ∧
  ((e.1 ∈ C ∧ y = (tgt e.1, e.2 - 1)) ∨ (e.1 ∉ C ∧ y = (tgt e.1, e.2)))

def sliceArrows {V A : Type} (src tgt : A → V) (C : Set A) (S0 : Set (V × Int)) : Set (A × Int) :=
  { e : A × Int | ∃ x : V × Int, x ∈ S0 ∧ ∃ y : V × Int, y ∈ S0 ∧ zEdge src tgt C e x y }

def isSlice {V A : Type} (src tgt : A → V) (C : Set A) (S0 : Set (V × Int)) : Prop :=
  (∀ v : V, ∃ l : Int, (v, l) ∈ S0 ∧ ∀ l' : Int, (v, l') ∈ S0 → l' = l) ∧
  (∀ e : A × Int, ∀ x y : V × Int,
    zEdge src tgt C e x y → x ∈ S0 → y ∈ S0 ∨ (y.1, y.2 + 1) ∈ S0)

def cutOfSlice {V A : Type} (src tgt : A → V) (C : Set A) (S0 : Set (V × Int)) : Set A :=
  { a : A | ¬ ∃ l : Int, (a, l) ∈ sliceArrows src tgt C S0 }

def isStrictSourceS {V A : Type} (src tgt : A → V) (C : Set A) (S0 : Set (V × Int))
    (x : V × Int) : Prop :=
  x ∈ S0 ∧
  (∀ e : A × Int, ∀ u : V × Int, zEdge src tgt C e u x → e ∉ sliceArrows src tgt C S0) ∧
  (∀ e : A × Int, ∀ y : V × Int, zEdge src tgt C e x y → e ∈ sliceArrows src tgt C S0)

def isStrictSinkS {V A : Type} (src tgt : A → V) (C : Set A) (S0 : Set (V × Int))
    (x : V × Int) : Prop :=
  x ∈ S0 ∧
  (∀ e : A × Int, ∀ y : V × Int, zEdge src tgt C e x y → e ∉ sliceArrows src tgt C S0) ∧
  (∀ e : A × Int, ∀ u : V × Int, zEdge src tgt C e u x → e ∈ sliceArrows src tgt C S0)

def muPlusS {V : Type} (S0 : Set (V × Int)) (x : V × Int) : Set (V × Int) :=
  (S0 \ ({x} : Set (V × Int))) ∪ ({(x.1, x.2 - 1)} : Set (V × Int))

def muMinusS {V : Type} (S0 : Set (V × Int)) (x : V × Int) : Set (V × Int) :=
  (S0 \ ({x} : Set (V × Int))) ∪ ({(x.1, x.2 + 1)} : Set (V × Int))

def isStrictSourceQ {V A : Type} (src tgt : A → V) (C' : Set A) (v : V) : Prop :=
  (∀ a : A, tgt a = v → a ∈ C') ∧ (∀ a : A, src a = v → a ∉ C')

def isStrictSinkQ {V A : Type} (src tgt : A → V) (C' : Set A) (v : V) : Prop :=
  (∀ a : A, src a = v → a ∈ C') ∧ (∀ a : A, tgt a = v → a ∉ C')

def muPlusQ {V A : Type} (src tgt : A → V) (C' : Set A) (v : V) : Set A :=
  (C' \ { a : A | tgt a = v }) ∪ { a : A | src a = v }

def muMinusQ {V A : Type} (src tgt : A → V) (C' : Set A) (v : V) : Set A :=
  (C' \ { a : A | src a = v }) ∪ { a : A | tgt a = v }

def claim_1 : Prop :=
  ∀ (V A : Type) (src tgt : A → V) (C : Set A),
    (∀ u v : V, QuiverConnected src tgt u v) →
    ∀ (S0 : Set (V × Int)),
      isSlice src tgt C S0 →
      ∀ (x : V × Int),
        x ∈ S0 →
        ((isStrictSourceS src tgt C S0 x ↔
            isStrictSourceQ src tgt (cutOfSlice src tgt C S0) x.1) ∧
         (isStrictSinkS src tgt C S0 x ↔
            isStrictSinkQ src tgt (cutOfSlice src tgt C S0) x.1)) ∧
        (isStrictSourceS src tgt C S0 x →
          muPlusQ src tgt (cutOfSlice src tgt C S0) x.1 =
            cutOfSlice src tgt C (muPlusS S0 x)) ∧
        (isStrictSinkS src tgt C S0 x →
          muMinusQ src tgt (cutOfSlice src tgt C S0) x.1 =
            cutOfSlice src tgt C (muMinusS S0 x))

end Audit.A3262s7
