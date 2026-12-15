import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s5

open Classical

universe u v

structure QuiverData where
  Vertex : Type u
  Arrow : Type v
  s : Arrow → Vertex
  e : Arrow → Vertex

inductive DArrow (Q : QuiverData.{u, v})
  | fwd (a : Q.Arrow)
  | bwd (a : Q.Arrow)

def DArrow.s {Q : QuiverData.{u, v}} : DArrow Q → Q.Vertex
  | DArrow.fwd a => Q.s a
  | DArrow.bwd a => Q.e a

def DArrow.e {Q : QuiverData.{u, v}} : DArrow Q → Q.Vertex
  | DArrow.fwd a => Q.e a
  | DArrow.bwd a => Q.s a

def IsWalk {Q : QuiverData.{u, v}} : List (DArrow Q) → Prop
  | [] => True
  | [_] => True
  | d1 :: d2 :: t => d1.e = d2.s ∧ IsWalk (d2 :: t)

def walkStart {Q : QuiverData.{u, v}} (x : Q.Vertex) : List (DArrow Q) → Q.Vertex
  | [] => x
  | d :: _ => d.s

def walkEnd {Q : QuiverData.{u, v}} (x : Q.Vertex) : List (DArrow Q) → Q.Vertex
  | [] => x
  | [d] => d.e
  | _ :: d2 :: t => walkEnd x (d2 :: t)

noncomputable def gDA {Q : QuiverData.{u, v}} (C : Set Q.Arrow) : DArrow Q → ℤ
  | DArrow.fwd a => if a ∈ C then 1 else 0
  | DArrow.bwd a => if a ∈ C then -1 else 0

noncomputable def gWalk {Q : QuiverData.{u, v}} (C : Set Q.Arrow) (l : List (DArrow Q)) : ℤ :=
  (l.map (gDA C)).sum

def compatible {Q : QuiverData.{u, v}} (C C' : Set Q.Arrow) : Prop :=
  ∀ (x : Q.Vertex) (l : List (DArrow Q)),
    IsWalk l → walkStart x l = walkEnd x l → gWalk C l = gWalk C' l

def strictSource {Q : QuiverData.{u, v}} (C : Set Q.Arrow) (x : Q.Vertex) : Prop :=
  (∀ a : Q.Arrow, Q.e a = x → a ∈ C) ∧ (∀ a : Q.Arrow, Q.s a = x → a ∉ C)

def strictSink {Q : QuiverData.{u, v}} (C : Set Q.Arrow) (x : Q.Vertex) : Prop :=
  (∀ a : Q.Arrow, Q.s a = x → a ∈ C) ∧ (∀ a : Q.Arrow, Q.e a = x → a ∉ C)

def muPlus {Q : QuiverData.{u, v}} (C : Set Q.Arrow) (x : Q.Vertex) : Set Q.Arrow :=
  (C \ {a : Q.Arrow | Q.e a = x}) ∪ {a : Q.Arrow | Q.s a = x}

def muMinus {Q : QuiverData.{u, v}} (C : Set Q.Arrow) (x : Q.Vertex) : Set Q.Arrow :=
  (C \ {a : Q.Arrow | Q.s a = x}) ∪ {a : Q.Arrow | Q.e a = x}

def claim_1 : Prop :=
  ∀ (Q : QuiverData.{u, v}) (C : Set Q.Arrow) (x : Q.Vertex),
    (strictSource C x →
      compatible (muPlus C x) C ∧ strictSink (muPlus C x) x ∧ muMinus (muPlus C x) x = C) ∧
    (strictSink C x →
      compatible (muMinus C x) C ∧ strictSource (muMinus C x) x ∧ muPlus (muMinus C x) x = C)

end Audit.A3262s5
