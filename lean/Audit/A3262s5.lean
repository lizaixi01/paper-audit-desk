import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s5

universe u

structure Quiver where
  Vertex : Type u
  Arrow : Type u
  source : Arrow → Vertex
  target : Arrow → Vertex

def IsWalk (Q : Quiver) : List (Q.Arrow × Bool) → Q.Vertex → Q.Vertex → Prop
  | [], x, y => x = y
  | (a, false) :: p, x, y => Q.source a = x ∧ IsWalk Q p (Q.target a) y
  | (a, true) :: p, x, y => Q.target a = x ∧ IsWalk Q p (Q.source a) y

def Cyclic (Q : Quiver) (p : List (Q.Arrow × Bool)) : Prop :=
  ∃ x, IsWalk Q p x x

noncomputable def grade (Q : Quiver) (C : Set Q.Arrow) (p : List (Q.Arrow × Bool)) : ℕ := by
  classical
  exact (p.map (fun q => if q.1 ∈ C then 1 else 0)).sum

def Compatible (Q : Quiver) (C C' : Set Q.Arrow) : Prop :=
  ∀ p : List (Q.Arrow × Bool), Cyclic Q p → grade Q C p = grade Q C' p

def incoming (Q : Quiver) (x : Q.Vertex) : Set Q.Arrow :=
  {a | Q.target a = x}

def outgoing (Q : Quiver) (x : Q.Vertex) : Set Q.Arrow :=
  {a | Q.source a = x}

def StrictSource (Q : Quiver) (C : Set Q.Arrow) (x : Q.Vertex) : Prop :=
  incoming Q x ⊆ C ∧ outgoing Q x ⊆ Cᶜ

def StrictSink (Q : Quiver) (C : Set Q.Arrow) (x : Q.Vertex) : Prop :=
  outgoing Q x ⊆ C ∧ incoming Q x ⊆ Cᶜ

def mutatePlus (Q : Quiver) (C : Set Q.Arrow) (x : Q.Vertex) : Set Q.Arrow :=
  (C \ incoming Q x) ∪ outgoing Q x

def mutateMinus (Q : Quiver) (C : Set Q.Arrow) (x : Q.Vertex) : Set Q.Arrow :=
  (C \ outgoing Q x) ∪ incoming Q x

def claim_1 : Prop :=
  ∀ (Q : Quiver.{u}) (C : Set Q.Arrow) (x : Q.Vertex),
    StrictSource Q C x →
      Compatible Q (mutatePlus Q C x) C ∧
      StrictSink Q (mutatePlus Q C x) x ∧
      mutateMinus Q (mutatePlus Q C x) x = C
  ∧
  ∀ (Q : Quiver.{u}) (C : Set Q.Arrow) (x : Q.Vertex),
    StrictSink Q C x →
      Compatible Q (mutateMinus Q C x) C ∧
      StrictSource Q (mutateMinus Q C x) x ∧
      mutatePlus Q (mutateMinus Q C x) x = C

end Audit.A3262s5
