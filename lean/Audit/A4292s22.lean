import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s22

open Finset Filter
open scoped Classical Topology

structure Net (V D : Type) where
  tail : D → V
  rev : D → D
  back : Function.Involutive rev

variable {X Y D E : Type}

def head (G : Net X D) (a : D) := G.tail (G.rev a)

def nextArc (G : Net X D) (a b : D) := head G a = G.tail b ∧ G.rev a ≠ b

def linked (G : Net X D) (keep : D → Prop) (v w : X) : Prop :=
  Relation.ReflTransGen (fun i j => ∃ a, keep a ∧ G.tail a = i ∧ head G a = j) v w

def connectedN (G : Net X D) := Nonempty X ∧ ∀ i j, linked G (fun _ => True) i j

noncomputable def degreeN (G : Net X D) (x : X) := Nat.card {a : D // G.tail a = x}

def orbitE (G : Net X D) (a : D) : Set D := {a, G.rev a}

def around (G : Net X D) (P : D → Prop) (a b : D) : Prop :=
  P a ∧ P b ∧ nextArc G a b

def onCycle (G : Net X D) (P : D → Prop) (a : D) : Prop :=
  Relation.TransGen (around G P) a a

def onReducedReturn (G : Net X D) (P : D → Prop) (a : D) : Prop :=
  P a ∧ ∃ b, Relation.ReflTransGen (around G P) a b ∧ head G b = G.tail a

def oneLoopy (G : Net X D) : Prop :=
  connectedN G ∧ ∀ e : D, ∀ v : X, ∃ a : D,
    linked G (fun d => d ∉ orbitE G e) v (G.tail a) ∧
      onReducedReturn G (fun d => d ∉ orbitE G e) a

def isRing (G : Net X D) : Prop :=
  connectedN G ∧ Finite X ∧ (∀ a, G.rev a ≠ a) ∧
    (∀ v, ∃ a b, a ≠ b ∧ ∀ t, G.tail t = v ↔ t = a ∨ t = b)

def claim_1 : Prop :=
  ∀ (V A : Type) (G : Net V A), connectedN G →
    let strongly := ∀ a b, Relation.ReflTransGen (nextArc G) a b
    (oneLoopy G ↔ strongly) ∧
    (strongly ↔ ¬isRing G ∧ ∀ v, ∃ a b, a ≠ b ∧ G.tail a = v ∧ G.tail b = v)

end Audit.A4292s22
