import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s27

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

def liveArc (G : Net X D) (U : Set X) (a : D) :=
  G.tail a ∈ U ∧ head G a ∈ U

def leafAt (G : Net X D) (U : Set X) (v : X) : Prop :=
  v ∈ U ∧ ∃! a, liveArc G U a ∧ G.tail a = v

def cutLeaf (G : Net X D) (U W : Set X) : Prop :=
  ∃ v, leafAt G U v ∧ W = U \ {v}

def finished (G : Net X D) (U : Set X) : Prop := ¬ ∃ v, leafAt G U v

abbrev Live (G : Net X D) (U : Set X) := {a : D // liveArc G U a}

def flipL (G : Net X D) (U : Set X) (a : Live G U) : Live G U :=
  ⟨G.rev a.val, a.property.2, by simp [head,G.back a.val,a.property.1]⟩

def sameCore (G : Net X D) (U W : Set X) : Prop :=
  ∃ f : U ≃ W, ∃ g : Live G U ≃ Live G W,
    ∀ a, (f ⟨G.tail a.val,a.property.1⟩).val = G.tail (g a).val ∧
           g (flipL G U a) = flipL G W (g a)

def claim_1 : Prop :=
  ∀ (V A : Type) [Finite V] [Finite A] (G : Net V A),
    (∃ U, Relation.ReflTransGen (cutLeaf G) Set.univ U ∧ finished G U ∧
      ∀ W, Relation.ReflTransGen (cutLeaf G) Set.univ W → finished G W → sameCore G U W) ∧
    ∀ U, Relation.ReflTransGen (cutLeaf G) Set.univ U →
      (finished G U ↔ ∀ a, liveArc G U a → onCycle G (liveArc G U) a)

end Audit.A4292s27
