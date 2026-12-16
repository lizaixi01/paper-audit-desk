import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s29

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

def includes (G : Net X D) (H : Net Y E) (f : X ↪ Y) (g : D ↪ E) :=
  ∀ a, H.tail (g a) = f (G.tail a) ∧ H.rev (g a) = g (G.rev a)

def orbitE (G : Net X D) (a : D) : Set D := {a, G.rev a}

def around (G : Net X D) (P : D → Prop) (a b : D) : Prop :=
  P a ∧ P b ∧ nextArc G a b

def onCycle (G : Net X D) (P : D → Prop) (a : D) : Prop :=
  Relation.TransGen (around G P) a a

def onReducedReturn (G : Net X D) (P : D → Prop) (a : D) : Prop :=
  P a ∧ ∃ b, Relation.ReflTransGen (around G P) a b ∧ head G b = G.tail a

noncomputable def ordG (G : Net X D) : ℤ :=
  (Nat.card (Set.range (orbitE G)) : ℤ) - Nat.card X

def pruned (G : Net X D) : Prop := ∀ v, degreeN G v ≠ 1

def claim_1 : Prop :=
  ∀ (V A W B : Type) [Finite V] [Finite A] [Finite W] [Finite B],
    ∀ (T : Net V A) (G : Net W B) (f : V ↪ W) (g : A ↪ B), includes T G f g →
    pruned T → pruned G → ordG T ≤ ordG G ∧
      ((¬ Function.Surjective f ∨ ¬ Function.Surjective g) → ordG T < ordG G)

end Audit.A4292s29
