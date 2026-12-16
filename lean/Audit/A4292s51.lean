import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s51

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

structure Roads (V E : Type) where
  src : E → V
  dst : E → V
  len : E → ℕ
  positive : ∀ a, 0 < len a

variable {V E : Type}

def runs (G : Roads V E) : V → V → List E → Prop
  | u,v,[] => u = v
  | u,v,a::p => u = G.src a ∧ runs G (G.dst a) v p

def walkSize (G : Roads V E) (p : List E) := (p.map G.len).sum

noncomputable def walkCount (G : Roads V E) (u v : V) (k : ℕ) : ENNReal :=
  ∑' _ : {p : List E // runs G u v p ∧ walkSize G p = k}, (1 : ENNReal)

def strong (G : Roads V E) : Prop :=
  ∀ u v, ∃ p, runs G u v p

noncomputable def perron (G : Roads V E) : ENNReal :=
  ⨆ u : V, limsup (fun k : ℕ => walkCount G u u k ^ (1 / (k:ℝ))) atTop

def turns (G : Net X D) : Roads D {p : D × D // nextArc G p.1 p.2} where
  src p := p.val.1
  dst p := p.val.2
  len _ := 1
  positive _ := Nat.zero_lt_one

noncomputable def irr (G : Net X D) := perron (turns G)

def Kept (G : Net X D) (e : D) := {a : D // a ≠ e ∧ a ≠ G.rev e}

noncomputable def shrink (G : Net X D) (u v : X) (e : D) : Net X (Kept G e) where
  tail a := if G.tail a.val = v then u else G.tail a.val
  rev a := ⟨G.rev a.val,fun h => a.property.2 ((G.back _).symm.trans (congrArg G.rev h)),
    fun h => a.property.1 (G.back.injective h)⟩
  back _ := Subtype.ext (G.back _)

def claim_1 : Prop :=
  ∀ (V A : Type) (G : Net V A) (u v w : V), u ≠ v →
    (¬ ∃ a, G.tail a = u ∧ head G a = v) →
    (∃ a, G.tail a = w ∧ head G a = u) → (∃ b, G.tail b = w ∧ head G b = v) →
    ∀ e, G.tail e = w → (head G e = u ∨ head G e = v) →
      irr G ≤ irr (shrink G u v e)

end Audit.A4292s51
