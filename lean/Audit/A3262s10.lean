import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s10

universe u

structure Qv where
  V : Type u
  A : Type u
  s : A → V
  e : A → V

def dblA (Q : Qv.{u}) : Type u := Q.A × Bool

def dblS (Q : Qv.{u}) (a : dblA Q) : Q.V :=
  if a.2 then Q.s a.1 else Q.e a.1

def dblE (Q : Qv.{u}) (a : dblA Q) : Q.V :=
  if a.2 then Q.e a.1 else Q.s a.1

inductive Wk (Q : Qv.{u}) : Q.V → Q.V → Type u
  | nil (x : Q.V) : Wk Q x x
  | cons {x y z : Q.V} (a : dblA Q) (hx : dblS Q a = x) (hy : dblE Q a = y)
      (p : Wk Q y z) : Wk Q x z

open Classical in
noncomputable def gArr (Q : Qv.{u}) (C : Set Q.A) (a : dblA Q) : ℤ :=
  if a.1 ∈ C then (if a.2 then 1 else -1) else 0

noncomputable def gWalk {Q : Qv.{u}} (C : Set Q.A) :
    {x y : Q.V} → Wk Q x y → ℤ
  | _, _, Wk.nil _ => 0
  | _, _, Wk.cons a _ _ p => gArr Q C a + gWalk C p

def compatible (Q : Qv.{u}) (C C' : Set Q.A) : Prop :=
  ∀ (x : Q.V) (p : Wk Q x x), gWalk C p = gWalk C' p

def strictSource (Q : Qv.{u}) (C : Set Q.A) (x : Q.V) : Prop :=
  (∀ a : Q.A, Q.e a = x → a ∈ C) ∧ (∀ a : Q.A, Q.s a = x → a ∉ C)

def strictSink (Q : Qv.{u}) (C : Set Q.A) (x : Q.V) : Prop :=
  (∀ a : Q.A, Q.s a = x → a ∈ C) ∧ (∀ a : Q.A, Q.e a = x → a ∉ C)

def muPlusC (Q : Qv.{u}) (C : Set Q.A) (x : Q.V) : Set Q.A :=
  (C \ {a | Q.e a = x}) ∪ {a | Q.s a = x}

def muMinusC (Q : Qv.{u}) (C : Set Q.A) (x : Q.V) : Set Q.A :=
  (C \ {a | Q.s a = x}) ∪ {a | Q.e a = x}

def cutStep (Q : Qv.{u}) (C C' : Set Q.A) : Prop :=
  (∃ x : Q.V, strictSource Q C x ∧ C' = muPlusC Q C x) ∨
  (∃ x : Q.V, strictSink Q C x ∧ C' = muMinusC Q C x)

def enoughCompatibles (Q : Qv.{u}) (C : Set Q.A) : Prop :=
  ∀ a : Q.A, ∃ C' : Set Q.A, compatible Q C C' ∧ a ∈ C'

def walkContains {Q : Qv.{u}} {x y : Q.V} (a : Q.A) : Wk Q x y → Prop
  | Wk.nil _ => False
  | Wk.cons b _ _ p => (b.1 = a ∧ b.2 = true) ∨ walkContains a p

def sufficientlyCyclic (Q : Qv.{u}) (C : Set Q.A) : Prop :=
  ∀ a : Q.A, ∃ (x : Q.V) (p : Wk Q x x), walkContains a p ∧ gWalk C p ≤ 1

open Classical in
noncomputable def ZQuiver (Q : Qv.{u}) (C : Set Q.A) : Qv.{u} where
  V := Q.V × ℤ
  A := Q.A × ℤ
  s := fun p => (Q.s p.1, p.2)
  e := fun p => (Q.e p.1, if p.1 ∈ C then p.2 - 1 else p.2)

def tauV {Q : Qv.{u}} {C : Set Q.A} (v : (ZQuiver Q C).V) : (ZQuiver Q C).V :=
  (v.1, v.2 + 1)

def tauVinv {Q : Qv.{u}} {C : Set Q.A} (v : (ZQuiver Q C).V) : (ZQuiver Q C).V :=
  (v.1, v.2 - 1)

def isSlice (Q : Qv.{u}) (C : Set Q.A) (S : Set (ZQuiver Q C).V) : Prop :=
  (∀ x : Q.V, ∃! l : ℤ, (x, l) ∈ S) ∧
  (∀ a : (ZQuiver Q C).A, (ZQuiver Q C).s a ∈ S →
    ((ZQuiver Q C).e a ∈ S ∨ tauV (C := C) ((ZQuiver Q C).e a) ∈ S))

def sliceStrictSource (Q : Qv.{u}) (C : Set Q.A)
    (S : Set (ZQuiver Q C).V) (x : (ZQuiver Q C).V) : Prop :=
  (∀ a : (ZQuiver Q C).A, (ZQuiver Q C).e a = x → (ZQuiver Q C).s a ∉ S) ∧
  (∀ a : (ZQuiver Q C).A, (ZQuiver Q C).s a = x → (ZQuiver Q C).e a ∈ S)

def sliceStrictSink (Q : Qv.{u}) (C : Set Q.A)
    (S : Set (ZQuiver Q C).V) (x : (ZQuiver Q C).V) : Prop :=
  (∀ a : (ZQuiver Q C).A, (ZQuiver Q C).s a = x → (ZQuiver Q C).e a ∉ S) ∧
  (∀ a : (ZQuiver Q C).A, (ZQuiver Q C).e a = x → (ZQuiver Q C).s a ∈ S)

def muPlusS (Q : Qv.{u}) (C : Set Q.A)
    (S : Set (ZQuiver Q C).V) (x : (ZQuiver Q C).V) : Set (ZQuiver Q C).V :=
  (S \ {x}) ∪ {tauVinv (C := C) x}

def muMinusS (Q : Qv.{u}) (C : Set Q.A)
    (S : Set (ZQuiver Q C).V) (x : (ZQuiver Q C).V) : Set (ZQuiver Q C).V :=
  (S \ {x}) ∪ {tauV (C := C) x}

def sliceStep (Q : Qv.{u}) (C : Set Q.A)
    (S S' : Set (ZQuiver Q C).V) : Prop :=
  (∃ x : (ZQuiver Q C).V, sliceStrictSource Q C S x ∧ S' = muPlusS Q C S x) ∨
  (∃ x : (ZQuiver Q C).V, sliceStrictSink Q C S x ∧ S' = muMinusS Q C S x)

def claim_1 : Prop :=
  ∀ (Q : Qv.{u}) (C : Set Q.A),
    enoughCompatibles Q C → sufficientlyCyclic Q C →
    (∀ C₁ C₂ : Set Q.A, compatible Q C C₁ → compatible Q C C₂ →
      Relation.ReflTransGen (cutStep Q) C₁ C₂) ∧
    (∀ S₁ S₂ : Set (ZQuiver Q C).V, isSlice Q C S₁ → isSlice Q C S₂ →
      Relation.ReflTransGen (sliceStep Q C) S₁ S₂)

end Audit.A3262s10
